use super::core::LayoutVerdict;
use crate::ast::{Expr, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::Ty;
use crate::shape::analyzer::BindingKey;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, PartialEq, Debug)]
pub enum Keep {
    Name(String),
    Ghost(usize),
    Slot,
}

#[derive(Clone)]
pub struct DoExitFree {
    pub site: usize,
    pub carrier: String,
    pub keeps: Vec<Keep>,
    pub detached: bool,
}

impl DoExitFree {
    pub fn plain(site: usize, carrier: String, keeps: Vec<Keep>) -> Self {
        Self {
            site,
            carrier,
            keeps,
            detached: false,
        }
    }

    pub fn release(site: usize, carrier: String) -> Self {
        Self {
            site,
            carrier,
            keeps: Vec::new(),
            detached: true,
        }
    }

    pub fn release_with_keeps(site: usize, carrier: String, keeps: Vec<Keep>) -> Self {
        Self {
            site,
            carrier,
            keeps,
            detached: true,
        }
    }
}

#[derive(Clone, Debug)]
pub struct TempFree {
    pub site: usize,
    pub keeps: Vec<Keep>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TagSrc {
    If(NodeId),
    Call(NodeId),
}

#[derive(Clone)]
pub struct ArmFreeEntry {
    pub carrier: String,
    pub tag: TagSrc,
    pub nothing_on: bool,
    pub keeps: Vec<Keep>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum KeyShape {
    Guard,
    GuardOffset(i64),
}

// Card 46: the border proof's VERDICT. The four conjunct booleans
// this struct once carried (starts_at_phys_zero, no_break,
// sole_writer, scalar) are the claim's own border_proof() check's
// conjuncts now — computed once at the lane's finalization, never
// read again; the fact the lowerer consumes is the verdict alone.
#[derive(Debug, Clone, Copy)]
pub struct FillProof {
    pub prefix_run: bool,
}

#[derive(Clone, Debug)]
pub struct FastStoreElig {
    pub loop_id: NodeId,
    // Card 48: the claimed base's binding key — the seal lookup and
    // the store's register read go through the key, never the name.
    pub base: BindingKey,
    pub key: KeyShape,
    pub row_reserve: bool,
}

// Card 29: the loop-exit written-extent seal. For a claimed fill
// (loop, base) whose stores are unconditional, whose mid-loop reads
// of the base are exactly the at-or-ahead guard-offset reads Card 33
// spared (a read that can observe the written extent — behind or at
// the cursor — keeps the kill), and driven by a guard that increments
// by one uniform constant, the loop's final written extent is
// statically derivable — the per-store span_len maintenance in the
// fast arm is replaced by ONE seal at the loop's exit block: extent =
// guard_final + (k + 1 - step), taken only when the loop ran at least
// one iteration (the entry < bound test), max'd against the existing
// len. k is the store index's offset from the guard, step the guard's
// increment. Every other claimed store keeps the in-arm maintenance.
#[derive(Clone, Debug)]
pub struct SealPlan {
    pub k: i64,
    pub step: i64,
}

// Card 45: a plan base speaks its allocation sites. The reserve and
// the claim are properties of the TABLE, and the table's identity is
// its site (the lattice's own key). Card 48: the base speaks its
// BINDING key — the (depth, name, generation) tuple the walk's scope
// stack minted at the loop point — and the lowerer resolves the
// register through it (`read_var_key`), never through a name lookup.
// sites holds the base's real lattice sites (root and ghost sentinels
// excluded — Card 44's no-local-no-claim law already dropped bases
// with none).
#[derive(Clone, Debug)]
pub struct PlanBase {
    pub key: BindingKey,
    pub sites: BTreeSet<usize>,
}

impl PlanBase {
    pub fn name(&self) -> &str {
        &self.key.name
    }
}

#[derive(Clone, Debug)]
pub struct ReservePlan {
    pub pre_header: Vec<PlanBase>,
    // Card 48: keyed by the base's binding key (site-derived —
    // Card 45's law), never by name.
    pub pre_satisfied: BTreeSet<BindingKey>,
    pub nested: Vec<BindingKey>,
    // The guard's own binding key at the loop point (Card 47's
    // recorded resolution, carried for the lowerer's header read).
    pub guard_key: BindingKey,
    pub ctor_reserves: BTreeSet<NodeId>,
    pub key_offset: Option<i64>,
}

#[derive(Clone)]
pub struct FnDef {
    pub params: Vec<String>,
    pub body: Vec<Stmt>,
    pub ret: Ty,
    pub signature: Option<Vec<Ty>>,
}

impl FnDef {
    pub fn body(&self) -> &[Stmt] {
        &self.body
    }
}

#[derive(Clone, Debug)]
pub struct FfiMint {
    pub name: String,
    pub elem: Ty,
    pub capacity: i64,
}

#[derive(Clone)]
pub enum FfiVerb {
    Load,
    ArgKind,
    Cdef,
    New { name: String },
    Sizeof { bytes: i64 },
    AsyncCreate,
    AsyncResume,
    AsyncYield,
    AsyncStatus,
    AsyncClose,
    Drive { base: String, sym: String },
}

#[derive(Clone)]
pub enum BuiltinVerb {
    Assert,
    Error,
    ToNumber,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyLane {
    Int,
    Str,
}

/// The Absent fact's key identity (Card 13c, `--nil=minimal`): the int
/// lane carries base-0 slot coordinates (`const_key_value`'s folding
/// law), the str lane carries the key's content. The lanes are disjoint —
/// a dynamic write in one never kills a proof in the other.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum NilKey {
    Int(i64),
    Str(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InstanceId(pub u32);

impl InstanceId {
    pub const ROOT: InstanceId = InstanceId(0);
}

#[derive(Clone, Debug)]
pub struct InstanceInfo {
    pub call: Option<NodeId>,
    pub fn_node: Option<NodeId>,
    pub params: Vec<String>,
    pub body: Vec<Stmt>,
    pub frame_base: usize,
    pub break_base: usize,
    pub env_face: Option<BTreeMap<String, Ty>>,
    pub ret: Option<Ty>,
    pub children: BTreeMap<NodeId, BTreeSet<InstanceId>>,
    pub creation_envs: BTreeMap<NodeId, NodeId>,
    pub closure_calls: BTreeSet<NodeId>,
    pub index_key_lanes: BTreeMap<NodeId, KeyLane>,
    pub access_elems: BTreeMap<NodeId, Ty>,
}

#[derive(Clone)]
pub struct ShapeFacts {
    pub sites: BTreeMap<NodeId, usize>,
    pub elems: Vec<Ty>,
    pub layouts: Vec<LayoutVerdict>,
    pub free_sites: BTreeSet<NodeId>,
    pub free_keeps: BTreeMap<NodeId, Vec<Keep>>,
    pub do_exit_frees: BTreeMap<(NodeId, u8), Vec<DoExitFree>>,
    pub root_exit_frees: Vec<DoExitFree>,
    pub stmt_temp_frees: BTreeMap<NodeId, Vec<TempFree>>,
    pub cond_temp_frees: BTreeMap<NodeId, Vec<usize>>,
    pub arm_temp_frees: BTreeMap<NodeId, Vec<usize>>,
    pub ret_path_frees: BTreeMap<NodeId, Vec<DoExitFree>>,
    pub break_path_frees: BTreeMap<NodeId, Vec<DoExitFree>>,
    pub ret_path_keep_frees: BTreeMap<NodeId, Vec<DoExitFree>>,
    pub ret_path_keep_temps: BTreeMap<NodeId, Vec<usize>>,
    pub rebind_frees: BTreeMap<NodeId, BTreeMap<String, Vec<Keep>>>,
    pub join_tags: BTreeMap<NodeId, bool>,
    pub call_tags: BTreeMap<NodeId, Vec<bool>>,
    pub store_ghost_keeps: BTreeMap<NodeId, Vec<usize>>,
    pub ctor_ghost_keeps: BTreeMap<NodeId, Vec<(usize, usize)>>,
    pub displace_keeps: BTreeMap<NodeId, Vec<Keep>>,
    pub release_sites: BTreeSet<NodeId>,
    pub release_keeps: BTreeMap<NodeId, Vec<Keep>>,
    pub rebind_releases: BTreeMap<NodeId, BTreeSet<String>>,
    pub rebind_release_keeps: BTreeMap<(NodeId, String), Vec<Keep>>,
    // Card 6 (model A): the names VALUE-rebound on the assignment arm —
    // the demotion set for the captured-cell ownership flag (the decl
    // arm's shadow displacements are deliberately absent; see the
    // OwnershipState note).
    pub assign_rebinds: BTreeSet<String>,
    // The capture-sever poison suppressed these bindings' own death
    // frees (the possibly-moved law) while their cells are borrowers
    // (the names were value-rebound): the cell's final content's freer
    // is the lowerer's env-drain, which reads the cell's slot back and
    // frees it when the last env holding the cell dies. Keyed by the
    // walk depth the binding died at.
    pub poisoned_cell_frees: BTreeSet<(usize, String)>,
    pub arm_free_sites: BTreeMap<NodeId, Vec<ArmFreeEntry>>,
    pub arm_rebind_frees: BTreeMap<NodeId, Vec<ArmFreeEntry>>,
    pub arm_do_exit_frees: BTreeMap<(NodeId, u8), Vec<ArmFreeEntry>>,
    pub arm_root_exit_frees: Vec<ArmFreeEntry>,
    pub move_poisons: BTreeMap<NodeId, BTreeSet<String>>,
    // THE MONOMORPHISM LEDGER (Card 39): a fact in this struct keyed
    // by a bare NodeId about a callee's body is shared by every
    // instance of that callee — expansion clones the body keeping
    // NodeIds — and is instance-safe only while one of two props
    // holds.
    //   (i) CALL-ARG ESCAPE: note_nil_escape (analyzer/nil.rs) kills
    //       every absence proof on a table passed into a call, so a
    //       callee's parameter reads never resolve a caller site nor
    //       prove absence.
    //   (ii) THE SIGNATURE PIN: enforce_monomorphic
    //       (checker/expand_call.rs) refuses an argument whose type
    //       differs from the first call's, so a callee body's
    //       parameter types are single-valued and every instance
    //       rules every type-dependent fact the same way. The refusal
    //       is pinned by cases/mono_call_refuse; the escape by
    //       cases/mono_call_arg_escape.
    // The families and the prop each rides:
    //   fast_stores, seal_plans — (ii): the lane's verdicts are
    //     value-kind and entry-constant facts about parameter bases.
    //   nil_reads — (i): its own KEYING INVARIANT below.
    //   eq_folds — (i) + (ii): its own KEYING NOTE below.
    //   trap_reads, trap_store_reads, probe_reads, guarded_eq_reads,
    //     box_exit_reads, two_probe_eqs — (ii) for the record gate (a
    //     parameter's key/elem faces are signature-fixed, so every
    //     instance records the same nodes) and (i) because each
    //     evaluation subtracts nil_reads, whose soundness is (i).
    // Rekey a family to (InstanceId, NodeId) at the same moment the
    // prop it rides relaxes — the relaxation is the one obvious edit
    // at enforce_monomorphic, and the rekey is its companion (Q15
    // stands: no rekeying today).
    pub fast_stores: BTreeMap<NodeId, FastStoreElig>,
    pub reserve_plans: BTreeMap<NodeId, ReservePlan>,
    // Card 48: the inner map is keyed by the claim's BINDING key —
    // the lowerer resolves the sealed table through it (`read_var_key`),
    // never through a name lookup (within one loop the move law kept
    // name and table 1:1; the key is what makes that law structural
    // instead of assumed).
    pub seal_plans: BTreeMap<NodeId, BTreeMap<BindingKey, SealPlan>>,
    // Card 30: the border seals — the same exit-seal machinery aimed
    // at the header's border field, for the FillProof claims (the
    // contiguous-prefix proofs) under --len=run. Value: the claim's
    // store key offset k (the guard's physical offset); the mint's
    // contiguity law pins the guard step to 1, so the law's final
    // border value is guard_final + k - (base-0 ? 1 : 0). Card 48:
    // keyed by the claim's binding key, like seal_plans.
    pub border_seals: BTreeMap<NodeId, BTreeMap<BindingKey, i64>>,
    // Card 45: keyed by ALLOCATION SITE — two tables are the same
    // table exactly when their sites are equal, so a proof minted for
    // one table can never answer a lookup for another (the by-name
    // key this replaces answered any site whose birth name matched).
    pub fill_proofs: BTreeMap<usize, FillProof>,
    pub site_names: BTreeMap<usize, String>,
    pub stored_ctor_parents: BTreeSet<usize>,
    pub substitutions: BTreeMap<usize, Ty>,
    pub row_reads: BTreeMap<usize, (String, usize)>,
    pub cell_children: BTreeMap<usize, BTreeSet<usize>>,
    pub fn_scope_keys: BTreeMap<NodeId, (NodeId, u8)>,
    pub fn_touched: BTreeMap<NodeId, BTreeSet<String>>,
    pub fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub fn_body_depths: BTreeMap<NodeId, usize>,
    pub boundary_elem: Option<Ty>,
    pub local_types: BTreeMap<(NodeId, InstanceId, String), Ty>,
    pub fn_defs: BTreeMap<NodeId, FnDef>,
    pub env_faces: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    pub env_face_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub env_face_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub closure_fields: BTreeMap<(usize, String), NodeId>,
    pub call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
    pub ffi_verbs: BTreeMap<NodeId, FfiVerb>,
    pub builtin_verbs: BTreeMap<NodeId, BuiltinVerb>,
    pub ffi_mints: BTreeMap<NodeId, FfiMint>,
    pub instances: BTreeMap<InstanceId, InstanceInfo>,
    // --nil=minimal: the Absent fact (Card 13c). Recorded only under the
    // flag; consumed by 13d. written/dyn/escaped are per allocation site,
    // statement-order unions converged by the walk's fixpoint (sticky
    // kills: a store anywhere kills a same-key proof everywhere). The
    // int lane holds base-0 slots, the str lane key contents; the lanes
    // are disjoint. nil_reads is evaluated after convergence: every
    // candidate site of the read must still prove the key absent.
    // KEYING INVARIANT (the Gemini pass, 12-07): nil_reads is keyed by
    // NodeId alone, which is sound ONLY because call-arg escape kills
    // every table passed into a function — a callee's reads through its
    // parameters therefore never carry a resolvable site and cannot
    // prove absence. (A callee-LOCAL table is a different surface: its
    // site is body-local, resolvable, and can prove absence — that
    // surface is why the eq_folds note below carries a second guard.)
    // Any future optimization that relaxes call-arg escape
    // (interprocedural may-write precision) must rekey nil_reads to
    // (InstanceId, NodeId) at the same time — instance collision is
    // otherwise unsound (the same callee node reads Present under one
    // argument and Absent under another).
    pub nil_written_int: BTreeMap<usize, BTreeSet<i64>>,
    pub nil_written_str: BTreeMap<usize, BTreeSet<String>>,
    pub nil_dyn_int: BTreeSet<usize>,
    pub nil_dyn_str: BTreeSet<usize>,
    pub nil_escaped: BTreeSet<usize>,
    pub nil_read_candidates: BTreeMap<NodeId, BTreeSet<(usize, NilKey)>>,
    pub nil_reads: BTreeSet<NodeId>,
    // Tier 3a (nil-presence-design §2, the typed-consumer row): the
    // Indeterminate reads a numeric pair consumes — the trap set. The
    // walk records every bracket read under an arithmetic/ordering
    // operand (--nil=minimal only); the evaluation subtracts nil_reads
    // (a proven-absent operand refuses at the checker, so its entry is
    // dead weight) and the lowerer mints the guarded load —
    // alm_tbl_get_trap — for the intersection that survives with an
    // int key and a scalar face. Runtime-arbitrated: the trap fires
    // exactly where the plain get would zero-fill, so no present cell
    // ever traps. Equality/concat stay out (the nil-probe row, not the
    // trap row). Tier 3b-iv landed the unary face: the UnOp::Neg arm
    // records the negation's direct operand (an Expr::Index read only —
    // -f(t[j]) is a Call, f(nil) is legal Lua; Field stays out). The
    // store face landed beside it (trap_store_reads — the split set,
    // its own wording and its own evaluator).
    pub trap_reads: BTreeSet<NodeId>,
    // Tier 3b-iv (nil-presence-design §2, the typed-consumer row — the
    // store face): the bracket reads a store's DIRECT RHS consumes —
    // the store-trap set. The walk records every IndexAssign whose
    // value is a bracket read (--nil=minimal only; Field stays out —
    // the str lane's key-lane check eats a dot read; `t[0] = f(t[j])`
    // is a Call, f(nil) is legal Lua; `t[0] = -t[j]` rides the unary
    // face's own record, Card 18) keyed to the destination's raw site
    // set; the evaluation subtracts nil_reads (a proven-absent RHS
    // types Any and the existing store typing rules refuse it —
    // nil_minimal_refuse_store's law, the trap is that refusal's
    // dynamic-key face) and gates the destination: every destination
    // site must carry a CONCRETE homogeneous elem face at convergence
    // (Q10's amendment — Table<Any> holds ALM_ANY_NIL, a nil RHS is
    // expressible alm there routing to Card 20's box-on-exit, never a
    // fatal; a site that never decided, widened, or cannot resolve
    // downgrades to the plain get, the honest miss). The lowerer mints
    // the store trap — alm_tbl_get_trap_store, the guarded load with
    // the store-face wording — for the intersection that survives with
    // an int key and a scalar or ptr face: the trap fires on the READ,
    // before any store lands (the plain get's zero-fill would poison
    // the destination cell and corrupt its border — the Luas store nil
    // here, the fake zero persists). Runtime-arbitrated like the trap
    // row: the trap fires exactly where the plain get would zero-fill,
    // so no present cell ever traps; the in-span hole left the runtime
    // with Card 34's contiguous-write law (a jump write parks instead
    // of advancing len, so the span predicate is presence-exact); the
    // str-KEY store downgrades (no skey
    // trap symbol — Q11's gate).
    pub trap_store_reads: BTreeSet<NodeId>,
    // Tier 3b-i (nil-presence-design §2, the nil-probe row —
    // split-presence): the bracket reads the nil literal is compared
    // against under == / ~= — the probe set. The walk records every
    // bracket read whose eq/ne sibling is the nil literal
    // (--nil=minimal only; Field stays out — the str lane's key-lane
    // check eats a dot read); the evaluation subtracts nil_reads (a
    // proven-absent operand folds true/false at the checker, 13d
    // extended — the probe fact must not collide with the fold
    // ruling) and the lowerer mints the presence call — alm_tbl_has,
    // an i64 bool — INSTEAD of the operand's load; the comparison
    // consumes presence against zero (has == 0 IS `== nil`). The
    // probe is the trap's zero-fill predicate read as its complement
    // — one law, two faces — so it fires exactly where the plain get
    // would zero-fill's complement sits: a present cell answers
    // present (the t[0] control rides it; Present is not a tracked
    // tier, so no compile-time fold exists to replace the call).
    // Repr-independent: no CellRepr generic, every elem face and both
    // key lanes ride. Two Indeterminate reads compared to each other
    // (`t[i] == t[j]`) stay OUT — no nil sibling, no candidate — and
    // agree by accident (nil==nil true, 0==0 true); recorded, not
    // ruled.
    pub probe_reads: BTreeSet<NodeId>,
    // Tier 3b (nil-presence-design §2, the guarded value — the lead's
    // finalized sheet, Q12 CLOSED): the bracket reads an eq/ne with a
    // NEVER-NIL scalar-or-table sibling consumes — the guarded value's
    // eq-scalar face. The walk records every bracket read whose ==/~=
    // sibling is not itself a value-carrying read and whose walk type is
    // a pinned scalar or a table (--nil=minimal only; the Nil sibling is
    // the probe's record above, byte-identical; Field stays out — the
    // str lane's key-lane check eats a dot read). The evaluation
    // subtracts nil_reads (a proven-absent operand folds at the checker
    // — absent == scalar is false, 13d — so its entry would collide with
    // the fold ruling, the probe's own mirror). The lowerer lowers the
    // eq through lower_guarded_read: obj and key once, the sibling
    // eagerly (source order), the presence call alm_tbl_has, and the
    // diamond — present compares the plain typed load, absent bakes the
    // nil comparison's own answer (false for ==, true for ~=). THE
    // SIBLING GATE IS THE SOUNDNESS LAW: the absent path is a constant
    // only when the sibling is never nil at runtime — a pinned scalar or
    // a table value; an Any/Unknown/Pending sibling can BE nil (nil ==
    // nil is true where the diamond would bake false), so it keeps the
    // plain path. Two reads compared to each other stay out — that is
    // the 2-probe tree, Card 21's own family (`two_probe_eqs`, landed
    // below: the fold's read-sibling residual closed there — the fold's
    // gate now excludes read siblings, so an absent-vs-Indeterminate
    // comparison rides the tree's reduction instead of baking false
    // where the Luas can answer true).
    pub guarded_eq_reads: BTreeSet<NodeId>,
    // Tier 3b (nil-presence-design §2, the box-on-exit row — the
    // escaping-dynamic consumer): the bracket reads a VALUE consumer
    // consumes where the value must cross as the dynamic cell — print's
    // direct bracket args, and the store's direct RHS whose destination
    // proved Table<Any> at convergence (the same candidates map the
    // store trap routes: homogeneous -> the trap, Any -> here, anything
    // else -> the plain get, the honest miss). The zero-fill miss does
    // not stay local here either: the value LEAVES the typed world (0
    // printed where the Luas print nil; 0 stored into an Any cell where
    // the Luas store nil), so the read lowers as the guarded value —
    // present packs the plain typed load (pack_any, localized to the
    // exit site; the source table stays 100% unboxed), absent mints
    // load_any_nil (ALM_ANY_NIL). The evaluation subtracts nil_reads (a
    // proven-absent read already types Any and mints load_any_nil at
    // the Index arm). Present is not a tracked tier: a present read
    // rides the same diamond, the runtime answer is the arbiter (the
    // probe's t[0] law). Since Card 34's contiguous-write law the
    // runtime's presence answer is span-exact (`[0, len)` fully
    // written — a jump write parks), so the diamond's two paths answer
    // exactly Present/absent with no in-span residue (D5's
    // zero-overhead layout still forbids a presence bitmap — the law
    // removed the gap at the write instead).
    pub box_exit_reads: BTreeSet<NodeId>,
    // Tier 3b (nil-presence-design §2, the two-probe eq — the lead's
    // finalized sheet, Q13 CLOSED): the eq/ne comparisons whose BOTH
    // operands are bracket reads. The walk records the eq node keyed to
    // its two operand nodes (--nil=minimal only; Field stays out — the
    // str lane's key-lane check eats a dot read). The evaluation
    // consults nil_reads: an eq whose operands are BOTH proven absent
    // stays out — the 13d fold owns it (nil == nil is true, a constant,
    // its own arm); what survives is the both-Indeterminate tree and
    // the mixed reduction. The lowerer lowers the eq through
    // lower_two_probe_eq: both (obj, key) pairs EAGERLY in source order
    // before any probe (the guarded-value contract, both sides of it),
    // then the 2-probe tree — presence parity first (has_l == has_r
    // answering false for == when one side is present and one absent:
    // the scalar/nil comparison's own answer), both-absent baking
    // nil == nil's true, both-present loading and comparing the plain
    // typed cells (zero boxing; the faces are the checker's compatible
    // pair, the cross-type law untouched). The mixed shape — exactly
    // one operand proven absent — is the tree's own reduction: the
    // absent side IS the nil value (13d's law), so the answer is the
    // surviving read's presence alone (has == 0 for ==, ~= its
    // negation), and the fold's read-sibling collision dies at the
    // checker (the fold's gate excludes read siblings — an
    // Indeterminate read can BE nil at runtime, so baking nil OP
    // sibling from its elem face was unsound; the absent side's Any
    // face compares against nil in every face, the probe's own law).
    // Runtime-arbitrated like the probe: the presence call answers,
    // the present cells compare. Since Card 34's contiguous-write law
    // the runtime's presence answer is span-exact (`[0, len)` fully
    // written — a jump write parks), so the two-probe tree's
    // presence-parity answers carry no in-span residue (D5's
    // zero-overhead layout still forbids a presence bitmap — the law
    // removed the gap at the write instead). A
    // present Table<Any> cell can hold the nil VALUE (ALM_ANY_NIL) —
    // the probe's own pre-existing residual class, the presence answer
    // is the arbiter there too (recorded, not widened).
    pub two_probe_eqs: BTreeSet<NodeId>,
    // Card 13d: the eq folds the checker ruled — a BinOp node keyed to
    // the constant its comparison folds onto (true/false), because one
    // operand is a proven-absent read and the other is a pinned scalar
    // (or another proven-absent read). The lowerer lowers both operands
    // (side effects ride source order) and then emits the constant
    // instead of a comparison. KEYING NOTE (the Gemini pass, 12-07, the
    // empirically verified shape): eq_folds is keyed by NodeId alone
    // for 13d. A callee-local table CAN enter nil_reads and fire a fold
    // inside a function body — `local function f(x) local t = {10}
    // return t[2] == x end` proves slot 2 absent on a body-local site,
    // and the fold fires there. NodeId-only keying is sound today
    // because CALLS ARE MONOMORPHIC: calling that f with f(0) and then
    // f(u[2]) refuses (the param cannot be Int for one call and Any for
    // another), so every call site resolves the same operand types and
    // every instance rules the fold the same way — the NodeId-keyed
    // entry is one ruling, never a union of disagreeing ones. Any
    // future card that relaxes monomorphic calls, or call-arg escape,
    // must rekey eq_folds AND nil_reads to (InstanceId, NodeId) at the
    // same time.
    pub eq_folds: BTreeMap<NodeId, bool>,
    pub ctor_lines: Vec<usize>,
    pub adopt_lines: BTreeMap<String, usize>,
    pub diagnostics: Vec<Diagnostic>,
}

impl ShapeFacts {
    pub fn elem_of(&self, ctor: &Expr) -> Ty {
        let id = self.sites[&ctor.id()];
        let elem = self.elems[id].clone();
        self.resolve_elem_type(elem)
    }

    fn resolve_elem_type(&self, ty: Ty) -> Ty {
        match &ty {
            Ty::Unknown(id) => match self.substitutions.get(id) {
                Some(resolved) => self.resolve_elem_type(resolved.clone()),
                None => ty,
            },
            Ty::Tbl(inner) => {
                let resolved = self.resolve_elem_type((**inner).clone());
                Ty::Tbl(Box::new(resolved))
            }
            _ => ty,
        }
    }

    pub fn resolved(&self, ty: &Ty) -> Ty {
        self.resolve_elem_type(ty.clone())
    }

    pub fn check_row_reads(&mut self) {
        let reads: Vec<(usize, String, usize)> = self
            .row_reads
            .iter()
            .map(|(&base, (name, depth))| (base, name.clone(), *depth))
            .collect();
        let mut reported: BTreeSet<usize> = BTreeSet::new();
        for (base, name, depth) in reads {
            let mut level: BTreeSet<usize> =
                self.cell_children.get(&base).cloned().unwrap_or_default();
            for _pierce in 2..=depth {
                let mut next: BTreeSet<usize> = BTreeSet::new();
                for row in level {
                    if reported.insert(row)
                        && matches!(
                            self.resolve_elem_type(self.elems[row].clone()),
                            Ty::Unknown(_)
                        )
                    {
                        let line = self.ctor_lines[row];
                        self.diagnostics.push(
                            Diagnostic::ty(format!(
                                "a row of '{name}' is read before it is \
                                 ever given a value (table site #{row})"
                            ))
                            .with_site(Some(line)),
                        );
                    }
                    if let Some(kids) = self.cell_children.get(&row) {
                        next.extend(kids.iter().copied());
                    }
                }
                level = next;
            }
        }
    }

    pub fn is_free(&self, stmt: &Stmt) -> bool {
        self.free_sites.contains(&stmt.id())
    }
}
