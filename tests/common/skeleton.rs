//! The `.ll`-facing skeleton reader: the canonical projection of one
//! `@alm_exec` body, strict for the census and lenient for the
//! stale-lock witness.

use std::collections::BTreeMap;

/// The strict allowlist: the symbols the clean locks call inside
/// `@alm_exec` (the frozen `CENSUS` in `ir_skeleton.rs`) plus the
/// forward allowances. Some are referenced by no lock at all
/// (`alm_ffi_load`, `alm_ffi_arg_kind`, `alm_ffi_call`,
/// `alm_tbl_set_row_skey`, `sys_exec_count`); three async symbols
/// are declared as a family by the two async locks but never called
/// (`alm_async_close`, `alm_async_create`, `alm_async_status`); one is
/// called only by the len-family locks (`alm_tbl_border_set`). The
/// allowances are harmless: the census test is exact and bidirectional
/// (set equality both ways, named on failure), so a new called symbol
/// fails it whichever list it is on. A clean lock's calls must all be
/// in this set; the lenient reader is the stale-lock witness's
/// exception.
pub(super) const SKELETON_SYMBOLS: &[&str] = &[
    "alm_any_eq",
    "alm_any_from_bool",
    "alm_any_from_float",
    "alm_any_from_int",
    "alm_any_from_str",
    "alm_any_len",
    "alm_any_print",
    "alm_assert_guard",
    "alm_async_close",
    "alm_async_create",
    "alm_async_resume",
    "alm_async_status",
    "alm_async_yield",
    "alm_div_zero_guard",
    "alm_error_raise",
    "alm_ffi_arg_kind",
    "alm_ffi_call",
    "alm_ffi_load",
    "alm_print_bool",
    "alm_print_float",
    "alm_print_int",
    "alm_print_nl",
    "alm_print_sep",
    "alm_print_string",
    "alm_str_concat",
    "alm_str_key",
    "alm_str_len",
    "alm_str_tonumber",
    "alm_tbl_free",
    "alm_tbl_free_except",
    "alm_tbl_free_except_n",
    "alm_tbl_free_detached",
    "alm_tbl_free_detached_keep",
    "alm_tbl_get",
    "alm_tbl_get_any",
    "alm_tbl_get_any_skey",
    "alm_tbl_get_skey",
    "alm_tbl_get_trap",
    "alm_tbl_get_trap_skey",
    "alm_tbl_get_trap_store",
    "alm_tbl_get_trap_store_skey",
    "alm_tbl_has",
    "alm_tbl_len",
    "alm_tbl_border_set",
    "alm_tbl_new",
    "alm_tbl_reserve",
    "alm_tbl_reserve_widened",
    "alm_tbl_set",
    "alm_tbl_set_any",
    "alm_tbl_set_any_skey",
    "alm_tbl_set_row",
    "alm_tbl_set_row_skey",
    "alm_tbl_set_row_keep",
    "alm_tbl_set_skey",
    "sys_alloc_count",
    "sys_exec_count",
];

/// One projected `@alm_exec` body: the canonical lines and the counts
/// a pin compares. `strreg` and `arg_kind` are the two backend-minted
/// datums — facts about the program, never skeleton rows.
#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub struct Skeleton {
    pub lines: Vec<String>,
    pub calls: usize,
    pub brs: usize,
    pub rets: usize,
    pub phis: usize,
    pub symbols: BTreeMap<String, usize>,
    pub strreg: Option<u64>,
    pub arg_kind: Option<i32>,
}

/// The canonical projection of one `.ll` text (a lock or freshly
/// emitted IR). Strict: every call must be in the census allowlist.
pub fn ll_skeleton(text: &str) -> Skeleton {
    ll_skeleton_mode(text, false)
}

#[derive(Clone, Debug)]
struct Store {
    slot: String,
    value: String,
    idx: usize,
}

#[derive(Clone, Debug)]
struct Load {
    slot: String,
    result: String,
    idx: usize,
}

#[derive(Clone, Debug)]
struct Zext {
    slot: String,
    src: String,
    idx: usize,
}

#[derive(Clone, Debug)]
struct Call {
    result: Option<String>,
    sym: String,
    args: Vec<String>,
}

struct Ctx<'a> {
    literals: &'a BTreeMap<String, String>,
    stores: &'a [Store],
    loads: &'a [Load],
    zexts: &'a [Zext],
    icmp_ne: &'a BTreeMap<String, String>,
    kf_slots: &'a BTreeMap<String, (String, usize)>,
}

pub(super) fn ll_skeleton_mode(text: &str, lenient: bool) -> Skeleton {
    let body = exec_body(text);
    let mut skeleton = Skeleton {
        strreg: strreg_datum(text),
        arg_kind: arg_kind_datum(text),
        ..Skeleton::default()
    };

    let mut defined_v: BTreeMap<String, ()> = BTreeMap::new();
    let mut literals: BTreeMap<String, String> = BTreeMap::new();
    let mut stores: Vec<Store> = Vec::new();
    let mut loads: Vec<Load> = Vec::new();
    let mut zexts: Vec<Zext> = Vec::new();
    let mut icmp_ne: BTreeMap<String, String> = BTreeMap::new();
    let mut kf_slots: BTreeMap<String, (String, usize)> = BTreeMap::new();

    for (idx, raw) in body.iter().enumerate() {
        let line = strip_meta(raw.trim());
        if line.is_empty() {
            continue;
        }
        if let Some((lhs, rhs)) = split_def(line) {
            if is_vreg(lhs) && defined_v.insert(lhs.to_string(), ()).is_some() {
                panic!("redefined {lhs} in @alm_exec at body line {idx}: {raw}");
            }
            if let Some(lit) = literal_def(rhs) {
                literals.insert(lhs.to_string(), lit);
            }
            if let Some(src) = zext_def(rhs) {
                zexts.push(Zext {
                    slot: lhs.to_string(),
                    src: src.to_string(),
                    idx,
                });
            }
            if let Some(slot) = load_slot(rhs) {
                loads.push(Load {
                    slot: slot.to_string(),
                    result: lhs.to_string(),
                    idx,
                });
            }
            if let Some(src) = icmp_ne_def(rhs) {
                icmp_ne.insert(src.to_string(), lhs.to_string());
            }
            if is_kf_slot(lhs)
                && let Some((base, i)) = gep_slot_def(rhs)
            {
                kf_slots.insert(lhs.to_string(), (base.to_string(), i));
            }
        }
        if let Some((value, slot)) = store_parts(line) {
            if is_kf_slot(slot) && !kf_slots.contains_key(slot) {
                panic!(
                    "store into %kf slot {slot} with no recorded GEP in @alm_exec at body line {idx}: {raw}"
                );
            }
            stores.push(Store {
                slot: slot.to_string(),
                value: value.to_string(),
                idx,
            });
        }
    }

    let ctx = Ctx {
        literals: &literals,
        stores: &stores,
        loads: &loads,
        zexts: &zexts,
        icmp_ne: &icmp_ne,
        kf_slots: &kf_slots,
    };

    for (idx, raw) in body.iter().enumerate() {
        let line = strip_meta(raw.trim());
        if line.is_empty() {
            continue;
        }
        if let Some(call) = parse_call(line) {
            if call.sym.starts_with("llvm.") {
                continue;
            }
            // Card F6a round 2: the compiled direct call names its
            // callee's node — `@alm_fn_<digits>` — a PROGRAM-GENERATED
            // family, not a fixed runtime symbol (the lock corpus's
            // first compiled-call lock is the flipped mutual-recursion
            // case). The skeleton classifies the whole family under
            // the canonical name `alm_fn_*` — one census row — and
            // the strict allowlist admits it beside the runtime
            // symbols. Every other symbol stays exactly as frozen.
            let family = compiled_call_family(&call.sym);
            let sym = family.clone().unwrap_or_else(|| call.sym.clone());
            if !lenient && family.is_none() && !SKELETON_SYMBOLS.contains(&call.sym.as_str()) {
                panic!(
                    "unknown skeleton symbol @{} in @alm_exec at body line {idx}: {raw}",
                    call.sym
                );
            }
            if lenient && !is_alm_or_sys(&call.sym) {
                panic!(
                    "non-alm symbol @{} in @alm_exec at body line {idx}: {raw}",
                    call.sym
                );
            }
            let mut result = call.result.as_deref().map(canonical_reg);
            let mut operands: Vec<String> = Vec::new();
            for arg in &call.args {
                let value = arg_value(arg);
                if is_dst_slot(value) {
                    assert!(
                        result.is_none(),
                        "call @{} has both a result and a dst scratch at body line {idx}",
                        call.sym
                    );
                    let load = loads
                        .iter()
                        .find(|l| l.slot == value && l.idx > idx)
                        .unwrap_or_else(|| {
                            panic!("no load after {value} for @{} at body line {idx}", call.sym)
                        });
                    result = Some(resolve_load_result(&load.result, &ctx));
                    continue;
                }
                operands.extend(resolve_value(value, idx, &ctx));
            }
            let mut parts: Vec<String> = Vec::new();
            if let Some(result) = result {
                parts.push(result);
            }
            parts.extend(operands);
            let canonical = if parts.is_empty() {
                format!("call @{}", call.sym)
            } else {
                format!("call @{} {}", call.sym, parts.join(" "))
            };
            skeleton.lines.push(canonical);
            skeleton.calls += 1;
            *skeleton.symbols.entry(sym).or_default() += 1;
            continue;
        }
        if let Some((cond, t, f)) = parse_br(line) {
            let mut parts: Vec<String> = Vec::new();
            if let Some(cond) = cond {
                parts.extend(resolve_value(&cond, idx, &ctx));
            }
            parts.push(t);
            if let Some(f) = f {
                parts.push(f);
            }
            skeleton.lines.push(format!("br {}", parts.join(" ")));
            skeleton.brs += 1;
            continue;
        }
        if let Some(value) = parse_ret(line) {
            let resolved = resolve_value(&value, idx, &ctx);
            assert_eq!(
                resolved.len(),
                1,
                "ret value expanded at body line {idx}: {raw}"
            );
            skeleton.lines.push(format!("ret {}", resolved[0]));
            skeleton.rets += 1;
            continue;
        }
        if let Some((lhs, incoming)) = parse_phi(line) {
            let mut parts: Vec<String> = vec![canonical_reg(&lhs)];
            for (value, label) in incoming {
                let resolved = resolve_value(&value, idx, &ctx);
                assert_eq!(
                    resolved.len(),
                    1,
                    "phi value expanded at body line {idx}: {raw}"
                );
                parts.push(resolved[0].clone());
                parts.push(label);
            }
            skeleton.lines.push(format!("phi {}", parts.join(" ")));
            skeleton.phis += 1;
        }
    }

    skeleton
}

fn exec_body(text: &str) -> Vec<String> {
    let mut body = Vec::new();
    let mut in_body = false;
    let mut found = 0;
    for raw in text.lines() {
        let line = raw.trim();
        if !in_body {
            if line.starts_with("define ") && line.contains("@alm_exec(") {
                found += 1;
                in_body = true;
                if let Some(pos) = line.find('{') {
                    let after = line[pos + 1..].trim();
                    if !after.is_empty() {
                        body.push(after.to_string());
                    }
                }
            }
            continue;
        }
        if line == "}" {
            in_body = false;
            continue;
        }
        body.push(raw.to_string());
    }
    assert_eq!(
        found, 1,
        "expected exactly one @alm_exec body, found {found}"
    );
    body
}

fn strreg_datum(text: &str) -> Option<u64> {
    let mut in_fn = false;
    let mut found: Option<u64> = None;
    for raw in text.lines() {
        let line = strip_meta(raw.trim());
        if !in_fn {
            if line.starts_with("define ") && line.contains("@.alm_strreg(") {
                in_fn = true;
            }
            continue;
        }
        if line == "}" {
            break;
        }
        if let Some(call) = parse_call(line)
            && call.sym == "alm_str_register"
        {
            assert!(
                found.is_none(),
                "two alm_str_register calls in @.alm_strreg"
            );
            let n = call
                .args
                .get(1)
                .map(|a| arg_value(a))
                .and_then(|v| v.parse::<u64>().ok())
                .unwrap_or_else(|| panic!("alm_str_register's pool size unreadable: {raw}"));
            found = Some(n);
        }
    }
    found
}

fn arg_kind_datum(text: &str) -> Option<i32> {
    let mut in_fn = false;
    let mut found: Option<i32> = None;
    for raw in text.lines() {
        let line = strip_meta(raw.trim());
        if !in_fn {
            if line.starts_with("define ") && line.contains("@alm_arg_kind(") {
                in_fn = true;
            }
            continue;
        }
        if line == "}" {
            break;
        }
        if let Some(rest) = line.strip_prefix("ret i32 ") {
            assert!(found.is_none(), "two ret i32 in @alm_arg_kind");
            let value = rest.split(',').next().unwrap_or(rest).trim();
            found = Some(
                value
                    .parse::<i32>()
                    .unwrap_or_else(|_| panic!("arg kind unreadable: {raw}")),
            );
        }
    }
    found
}

fn strip_meta(line: &str) -> &str {
    if let Some(pos) = line.find(", !") {
        line[..pos].trim_end()
    } else {
        line
    }
}

fn split_def(line: &str) -> Option<(&str, &str)> {
    let (lhs, rhs) = line.split_once(" = ")?;
    lhs.starts_with('%').then_some((lhs, rhs))
}

fn is_vreg(lhs: &str) -> bool {
    lhs.strip_prefix("%v")
        .is_some_and(|r| !r.is_empty() && r.bytes().all(|b| b.is_ascii_digit()))
}

fn literal_def(rhs: &str) -> Option<String> {
    if let Some(c) = rhs.strip_prefix("add i64 0, ") {
        return Some(c.trim().to_string());
    }
    if let Some(x) = rhs.strip_prefix("fadd double 0.0, ") {
        return Some(x.trim().to_string());
    }
    if let Some(b) = rhs.strip_prefix("or i1 0, ") {
        return Some(b.trim().to_string());
    }
    if rhs.trim() == "inttoptr i64 0 to ptr" {
        return Some("null".to_string());
    }
    if let Some(c) = rhs.strip_prefix("add i128 0, ") {
        return Some(c.trim().to_string());
    }
    None
}

fn zext_def(rhs: &str) -> Option<&str> {
    let rest = rhs.strip_prefix("zext i1 ")?;
    let (src, _) = rest.split_once(" to ")?;
    Some(src.trim())
}

/// The Bool normalization: `%vN = icmp ne i8 %tsN.c, 0`. The `%tsN.c`
/// load is the raw element; `%vN` is the IR Bool the skeleton carries.
fn icmp_ne_def(rhs: &str) -> Option<&str> {
    let rest = rhs.strip_prefix("icmp ne i8 ")?;
    let (src, _) = rest.split_once(", 0")?;
    Some(src.trim())
}

fn load_slot(rhs: &str) -> Option<&str> {
    let rest = rhs.strip_prefix("load ")?;
    let (_, slot) = rest.split_once(", ptr ")?;
    Some(slot.split(',').next()?.trim())
}

/// The 2+-keep `TableFreeExcept` slot name: `%kf<f>.s<i>`. The suffix
/// keeps the string-table's `%ts*.slot` GEPs — same instruction shape,
/// different base — out of the slot map.
fn is_kf_slot(slot: &str) -> bool {
    let Some((base, idx)) = slot.split_once('.') else {
        return false;
    };
    let Some(f) = base.strip_prefix("%kf") else {
        return false;
    };
    if f.is_empty() || !f.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    let Some(i) = idx.strip_prefix('s') else {
        return false;
    };
    !i.is_empty() && i.bytes().all(|b| b.is_ascii_digit())
}

/// The slot GEP the fixed 2+-keep emission writes before each store:
/// `%kfN.sI = getelementptr inbounds [N x ptr], ptr %kfN, i64 0, i64 I`
/// — the slot's base and index, never guessed.
fn gep_slot_def(rhs: &str) -> Option<(&str, usize)> {
    let rest = rhs.strip_prefix("getelementptr inbounds ")?;
    let (_, tail) = rest.split_once(", ptr ")?;
    let mut parts = tail.split(", ");
    let base = parts.next()?.trim();
    let zero = parts.next()?;
    let index = parts.next()?;
    if zero != "i64 0" || !index.starts_with("i64 ") {
        return None;
    }
    let i = index["i64 ".len()..].trim().parse::<usize>().ok()?;
    Some((base, i))
}

fn store_parts(line: &str) -> Option<(&str, &str)> {
    let rest = line.strip_prefix("store ")?;
    let (value_ty, slot) = rest.split_once(", ptr ")?;
    let value = value_ty
        .split_once(' ')
        .map(|(_, v)| v.trim())
        .unwrap_or(value_ty.trim());
    let slot = slot.split(',').next()?.trim();
    Some((value, slot))
}

fn parse_call(line: &str) -> Option<Call> {
    let (result, rest) = if let Some((lhs, rhs)) = line.split_once(" = call ") {
        (Some(lhs.trim().to_string()), rhs.trim())
    } else {
        let rest = line.strip_prefix("call ")?;
        (None, rest.trim())
    };
    let at = rest.find('@')?;
    let open = rest[at..].find('(')? + at;
    let sym = rest[at + 1..open].to_string();
    let close = rest.rfind(')')?;
    let args = split_args(&rest[open + 1..close]);
    Some(Call { result, sym, args })
}

fn split_args(s: &str) -> Vec<String> {
    if s.trim().is_empty() {
        return Vec::new();
    }
    s.split(',').map(|a| a.trim().to_string()).collect()
}

fn arg_value(arg: &str) -> &str {
    arg.split_once(' ')
        .map(|(_, v)| v.trim())
        .unwrap_or(arg.trim())
}

fn canonical_reg(reg: &str) -> String {
    if let Some(num) = reg.strip_prefix("%a").and_then(|r| r.strip_suffix(".eq")) {
        format!("%v{num}")
    } else {
        reg.to_string()
    }
}

fn is_dst_slot(value: &str) -> bool {
    value
        .strip_prefix("%ts")
        .and_then(|r| r.strip_suffix(".dst"))
        .is_some()
}

fn is_alm_or_sys(sym: &str) -> bool {
    sym.starts_with("alm_") || sym.starts_with("sys_")
}

/// Card F6a round 2: the compiled direct call's symbol family —
/// `alm_fn_<digits>`, the callee fn's node id — canonicalized to
/// `alm_fn_*` for the skeleton's symbol map and the lock census. A
/// symbol that merely STARTS with the prefix but is not a node id
/// (none today) stays literal, so a future runtime symbol can never
/// hide behind the family rule.
fn compiled_call_family(sym: &str) -> Option<String> {
    let id = sym.strip_prefix("alm_fn_")?;
    if !id.is_empty() && id.bytes().all(|b| b.is_ascii_digit()) {
        Some("alm_fn_*".to_string())
    } else {
        None
    }
}

fn canonical_label(label: &str) -> String {
    let label = label.trim();
    let name = label.strip_prefix('%').unwrap_or(label);
    // `bN` is every corpus block; `btsN` is `TableSetFast`'s growing
    // split, known to the backend but with no lock witness. Anything
    // else is a grammar hole: fail with the label rather than guess.
    let numbered = |prefix: &str| {
        name.strip_prefix(prefix)
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    };
    assert!(
        numbered("bts") || numbered("b"),
        "unknown label %{name} in @alm_exec"
    );
    format!("%{name}")
}

fn canonical_literal(value: &str) -> String {
    match value {
        "true" => "1".to_string(),
        "false" => "0".to_string(),
        _ => value.to_string(),
    }
}

fn parse_br(line: &str) -> Option<(Option<String>, String, Option<String>)> {
    let rest = line.strip_prefix("br ")?;
    if let Some(label) = rest.strip_prefix("label ") {
        return Some((None, canonical_label(label), None));
    }
    let rest = rest.strip_prefix("i1 ")?;
    let (cond, labels) = rest.split_once(", label ")?;
    let (t, f) = labels.split_once(", label ")?;
    Some((
        Some(cond.trim().to_string()),
        canonical_label(t),
        Some(canonical_label(f)),
    ))
}

fn parse_ret(line: &str) -> Option<String> {
    let rest = line.strip_prefix("ret ")?;
    if rest.trim() == "void" {
        panic!("ret void inside @alm_exec: {line}");
    }
    let (ty, value) = rest.split_once(' ')?;
    assert_eq!(ty, "ptr", "unexpected return type in @alm_exec: {line}");
    Some(value.trim().to_string())
}

fn parse_phi(line: &str) -> Option<(String, Vec<(String, String)>)> {
    let (lhs, rhs) = line.split_once(" = phi ")?;
    let (_ty, incoming) = rhs.split_once(' ')?;
    let mut pairs = Vec::new();
    let mut rest = incoming.trim();
    while let Some(start) = rest.find('[') {
        let end = rest[start..].find(']')? + start;
        let inner = &rest[start + 1..end];
        let (value, label) = inner.split_once(',')?;
        pairs.push((value.trim().to_string(), canonical_label(label)));
        rest = &rest[end + 1..];
    }
    assert!(!pairs.is_empty(), "phi with no incoming pairs: {line}");
    Some((lhs.to_string(), pairs))
}

fn resolve_value(value: &str, idx: usize, ctx: &Ctx<'_>) -> Vec<String> {
    if value.starts_with('%') {
        let canonical = canonical_reg(value);
        if canonical != value {
            return vec![canonical];
        }
        if let Some((base, suffix)) = value.split_once('.')
            && base.starts_with("%ts")
        {
            match suffix {
                "valp" => {
                    let store = ctx
                        .stores
                        .iter()
                        .rev()
                        .find(|s| s.slot == value && s.idx < idx)
                        .unwrap_or_else(|| panic!("no store before {value} at body line {idx}"));
                    return resolve_value(&store.value, store.idx, ctx);
                }
                "dst" => {
                    let load = ctx
                        .loads
                        .iter()
                        .find(|l| l.slot == value && l.idx > idx)
                        .unwrap_or_else(|| panic!("no load after {value} at body line {idx}"));
                    return vec![resolve_load_result(&load.result, ctx)];
                }
                "wide" => {
                    let z = ctx
                        .zexts
                        .iter()
                        .rev()
                        .find(|z| z.slot == value && z.idx < idx)
                        .unwrap_or_else(|| panic!("no zext before {value} at body line {idx}"));
                    return resolve_value(&z.src, z.idx, ctx);
                }
                "z" | "c" => {
                    if let Some(z) = ctx
                        .zexts
                        .iter()
                        .rev()
                        .find(|z| z.slot == value && z.idx < idx)
                    {
                        return resolve_value(&z.src, z.idx, ctx);
                    }
                    if let Some(lhs) = ctx.icmp_ne.get(value) {
                        return vec![canonical_reg(lhs)];
                    }
                    panic!("no zext or Bool normalization for {value} at body line {idx}");
                }
                "slot" | "s" | "d" => {
                    panic!("scratch slot {value} reached a kept line at body line {idx}")
                }
                _ => panic!("unknown scratch suffix {value} at body line {idx}"),
            }
        }
        if value.starts_with("%kf") {
            // The 2+-keep `TableFreeExcept`: the kept rows ride a slot
            // array whose addresses the GEPs mint (`%kfN.sI`). Take the
            // stores into the base's slots ordered by index — the
            // emitter writes in order, the reader must not depend on
            // it.
            let mut slots: Vec<(usize, &Store)> = ctx
                .stores
                .iter()
                .filter(|s| s.idx < idx)
                .filter_map(|s| {
                    ctx.kf_slots
                        .get(&s.slot)
                        .filter(|(base, _)| base.as_str() == value)
                        .map(|&(_, i)| (i, s))
                })
                .collect();
            slots.sort_by_key(|(i, _)| *i);
            let mut out = Vec::new();
            for (_, store) in slots {
                out.extend(resolve_value(&store.value, store.idx, ctx));
            }
            return out;
        }
        if value.starts_with("%t") && value.contains(".0") {
            panic!("floor temp {value} reached a kept line at body line {idx}");
        }
        if let Some(lit) = ctx.literals.get(value) {
            return vec![canonical_literal(lit)];
        }
        return vec![value.to_string()];
    }
    vec![canonical_literal(value)]
}

/// The value a `%tsN.dst` load carries. A `%vN` load is already the IR
/// value; an i8 load is the raw Bool, normalized by `icmp ne … 0` into
/// the `%vN` the IR names; an i8 zext is the same normalization in the
/// other direction.
fn resolve_load_result(result: &str, ctx: &Ctx<'_>) -> String {
    if is_vreg(result) {
        return result.to_string();
    }
    if let Some(z) = ctx.zexts.iter().rev().find(|z| z.slot == result) {
        let vals = resolve_value(&z.src, z.idx, ctx);
        assert_eq!(vals.len(), 1, "load result {result} expanded");
        return vals[0].clone();
    }
    if let Some(lhs) = ctx.icmp_ne.get(result) {
        return canonical_reg(lhs);
    }
    panic!("load result {result} is neither a %vN nor a Bool normalization");
}
