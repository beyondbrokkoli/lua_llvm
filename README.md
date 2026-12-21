`alm` is an ahead-of-time Lua-to-LLVM compiler written in Rust, built around a **zero-runtime-overhead** philosophy: no garbage collector, no pervasive reference counting, and deterministic compile-time memory management enforced by a static ownership and lifetime solver.

Programs inside the static horizon compile down to lean native binaries with typed table layouts, inlined monomorphic calls, and statically scheduled deallocations.

---

## Core Design & Mechanics

### 1. Static Ownership & Single-Owner Tables
Instead of tracing heaps at runtime, `alm` tracks table allocations, nested slots, and borrows across per-instance control-flow graphs:

- **Single-owner semantics:** Each table row has a clear owning binding or housing table slot. Aliasing a row into two competing owning bindings is rejected at compile time.
- **Displace-with-keep detachment:** If a table slot holding a nested row is overwritten (`t[0] = {9}`) while a live borrower still holds a reference to the previous occupant (`r = t[0]`), the solver derives a **keep** for that store. At runtime, the displaced row is marked *detached* rather than freed prematurely, and its eventual single deallocation is scheduled at the borrower's teardown.
- **Fail-loud native runtime (`crates/alm-rt`):** Memory safety invariants are verified rather than silently violated. Freed table headers are poisoned (`FREE_POISON_ESIZE`) so any use-after-free or double-free aborts immediately with a diagnostic, and an exit allocation census catches leaks at process termination.

### 2. NaN64 Values & Typed Table Layouts
Tables are specialized by inferred element shape (e.g., dense `Int`, `Float`, `Bool`, `Ptr`, or sparse `Str`-keyed layouts), falling back to a compact **NaN64** `Any` representation only where values are polymorphic.

### 3. Monomorphic Inline Call Expansion & Zero-GC Closures
Functions and closures inside the static horizon are expanded inline at their call sites rather than going through dynamic dispatch tables:

- Non-escaping functions inline directly with zero call or allocation overhead.
- Capturing closures store captured bindings in compiler-managed environment tables whose lifetimes and detached-row teardowns are tracked statically alongside normal scopes.

---

## Compiler Pipeline

| Stage | Location | Responsibility |
|---|---|---|
| **Parser & AST** | `src/parser.rs`, `src/ast.rs` | Parses Lua source into an AST with source-anchored diagnostics (`src/diag.rs`). |
| **Shape & Expansion Checker** | `src/shape/` | Infers table/element shapes, validates capture legality, and resolves monomorphic call-site expansions. |
| **Ownership & Lifetime Solver** | `src/shape/analyzer/` | Builds per-instance CFGs, runs fixed-point dataflow analysis over allocations and borrows, derives displace keeps, and checks lifetime rules. |
| **Typed SSA IR & Lowering** | `src/ir/`, `src/lowerer/` | Lowers expanded AST and ownership facts into a typed SSA IR with explicit scope/edge frees, keep-aware stores, and scoped detached teardowns. |
| **LLVM Backend** | `src/backend/` | Emits LLVM IR and links native executables against `alm-rt`. |
| **Runtime** | `crates/alm-rt/` | Native table implementation, keep-aware displacement/detachment, header poison checks, and exit leak census. |

---

## Building

### Prerequisites
- A recent **Rust toolchain** (Cargo / `rustc`)
- **LLVM / Clang** available on `PATH` for compiling and linking native executables

### Build Commands

```bash
# Debug build
cargo build --workspace

# Optimized release build
cargo build --release --workspace
```

The compiler driver binary is built at `target/debug/alm` (debug) or `target/release/alm` (release).

---

## Usage

Compile a Lua script to a standalone native binary and run it:

```bash
./target/release/alm --exe -o hello hello.lua
./hello
```

### Example

```lua
local t = { {1} }

local function make_reader()
  local r = t[0]
  local g = function()
    print(r[0])
  end
  return g
end

local g = make_reader()
t[0] = {9}   -- detaches {1} via a derived keep instead of freeing under g
g()          -- prints 1
g()          -- prints 1; detached row and env are reclaimed cleanly at exit
```

### Compiler Inspection Flags

`alm` exposes its intermediate analysis and IR stages directly from the CLI:

```bash
# Dump inferred table layouts, call-site instances, and closure capture faces
./target/release/alm --dump-shape example.lua

# Dump per-instance ownership states, allocation origins, and derived displace keeps
./target/release/alm --dump-own example.lua

# Dump the lowered typed SSA IR (including explicit frees and keep operands)
./target/release/alm --dump-ir example.lua
```

