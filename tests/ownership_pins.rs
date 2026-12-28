//! The exit-fate pins: hand-written programs, each asserting what the
//! organ's law says — derived from its code, never from a run — and
//! carrying the exact count for its source. The temp-fate programs
//! (T1–T9), the scope-death and root-drain programs (S1–S9), the
//! return and break edge programs (E1–E9), and the displacement-keep
//! programs (K1–K10). Facts are
//! addressed through the rendered dump: a section by name, a statement
//! by line, a ctor site by the line it was born on — never a raw id.
//! Where two ctors share a line (T9, L1 and its control, E5 and the
//! corpus break twin) the pin destructures the statement to the ctor
//! nodes, or reads the sites born on the line.
//!
//! The one lease, `known_lease/field-obj-arm-scan`, is RETIRED: S1
//! landed (the arm-temp planner descends a Field's obj), the
//! assertion is an ordinary pin now, and the law's corpus case is
//! `cases/91_pin_field_obj_arm_scan.lua`.

mod common;

use alm::ast::{BinOp, Expr, NodeId, Stmt};
use alm::shape::ShapeFacts;
use common::{
    analyze_with_lever, cases_dir, count_exit_families, ir_skeleton, lowered, section, site_of,
};

const T1: &str = "local f = function() return {1, 2} end\n\
                  print(f()[0])\n\
                  print(({3, 4})[0])\n\
                  local g = function(x) print(x[0]) end\n\
                  g({9, 8})\n";

const T2: &str = "local t = {1, 2}\n\
                  local u = {3}\n\
                  t = {4}\n\
                  print(t[0] + u[0])\n";

const T3: &str = "local flag = ({1})[0]\n\
                  print(flag)\n";

const T4: &str = "print(#{10, 20})\n\
                  local a = {}\n\
                  print(a == {})\n";

const T5: &str = "local carrier = {{9}}\n\
                  local mv = function(x) carrier[1] = x end\n\
                  mv({7, 8})\n\
                  local br = function(x) return x end\n\
                  br({5})\n\
                  local st = function(t) t[9] = 1 end\n\
                  st({})\n";

const T6: &str = "print(({1})[0] == 1 and ({2})[0] == 2)\n\
                  print(({1})[0] == 9 or ({2})[0] == 2)\n";

const T7: &str = "if ({1})[0] == 1 then print(9) end\n\
                  local i = 0\n\
                  while ({5})[i] == 5 do i = i + 1 end\n";

const T8: &str = "local outer = function()\n\
                  \x20   local inner = function()\n\
                  \x20       print(({7})[0])\n\
                  \x20   end\n\
                  \x20   inner()\n\
                  \x20   print(({8})[0])\n\
                  end\n";

const T9: &str = "print({{1}} == {{2}})\n";

/// The leased shape: the record hangs off a `Field`'s obj.
const L1: &str = "local r = ({ n = 1 == 1 and ({1})[0] == 1 }).n\n\
                  print(r)\n";

/// The same record bound directly — the lease's control.
const L1_CONTROL: &str = "local r = { n = 1 == 1 and ({1})[0] == 1 }\n\
                          print(r.n)\n";

/// One entry line of a temp-frees section — `  @line L sites [a b]`
/// — as `(line, freed sites)`. A stmt temp carrying keeps renders
/// `n keeps: …` inside the list (`ghost N` and `slot` among the
/// keeps); the keeps ride the temp, so the sites come out alone.
fn temp_entries(dump: &str, name: &str) -> Vec<(u32, Vec<usize>)> {
    section(dump, name)
        .iter()
        .map(|line| {
            let (at, list) = line
                .trim()
                .strip_prefix("@line ")
                .and_then(|rest| rest.split_once(" sites ["))
                .unwrap_or_else(|| panic!("not a temp-frees entry: {line:?}"));
            let list = list
                .strip_suffix(']')
                .unwrap_or_else(|| panic!("the entry's site list closes: {line:?}"));
            let sites = if list.is_empty() {
                Vec::new()
            } else {
                keep_tolerant_sites(list)
            };
            (at.parse().expect("a line number"), sites)
        })
        .collect()
}

/// The sites of one entry's list, skipping each temp's keeps: a site
/// followed by `keeps:` opens a comma-joined keep run — names, `ghost
/// N` (whose number must not read as a site) and `slot` — that ends at
/// the run's last keep, where the next bare site (or the list's end)
/// follows.
fn keep_tolerant_sites(list: &str) -> Vec<usize> {
    let mut sites = Vec::new();
    let mut tokens = list.split(' ').peekable();
    while let Some(token) = tokens.next() {
        let Ok(site) = token.parse::<usize>() else {
            panic!("a site id: {list:?}");
        };
        if tokens.peek() != Some(&"keeps:") {
            sites.push(site);
            continue;
        }
        tokens.next();
        while let Some(keep) = tokens.next() {
            if keep == "ghost" {
                tokens.next();
                continue;
            }
            if keep.ends_with(',') || keep == "slot" {
                continue;
            }
            break;
        }
    }
    sites
}

/// The lines carrying an entry in a temp-frees section, in dump order.
fn temp_lines(dump: &str, name: &str) -> Vec<u32> {
    temp_entries(dump, name)
        .iter()
        .map(|(line, _)| *line)
        .collect()
}

/// The sites freed under the one entry at `line`.
fn temp_sites_at(dump: &str, name: &str, line: u32) -> Vec<usize> {
    let mut at: Vec<Vec<usize>> = temp_entries(dump, name)
        .into_iter()
        .filter(|(at, _)| *at == line)
        .map(|(_, sites)| sites)
        .collect();
    assert_eq!(
        at.len(),
        1,
        "exactly one {name} entry sits at line {line}:\n{}",
        section(dump, name).join("\n")
    );
    at.remove(0)
}

/// Every site whose ctor was born at `line` — the `  site N @line L`
/// rows — in site order.
fn sites_born_at(dump: &str, line: u32) -> Vec<usize> {
    dump.lines()
        .filter_map(|row| {
            let (site, rest) = row.strip_prefix("  site ")?.split_once(" @line ")?;
            let born = rest.split_once(' ')?.0;
            (born.parse::<u32>() == Ok(line)).then(|| site.parse().expect("a site id"))
        })
        .collect()
}

/// The site born at `line`, where the program keeps one ctor per line.
fn site_born_at(dump: &str, line: u32) -> usize {
    let mut born = sites_born_at(dump, line);
    assert_eq!(born.len(), 1, "exactly one ctor is born at line {line}");
    born.remove(0)
}

/// The right operand of the record's `and`, and the ctor it indexes:
/// the arm key the law wants, and the site it must free. Both L1
/// programs hold the same record.
fn leased_arm(record: &Expr) -> (NodeId, NodeId) {
    let Expr::TableCtor { entries, .. } = record else {
        panic!("the program builds one record ctor");
    };
    let Expr::BinaryOp {
        op: BinOp::And,
        right,
        ..
    } = &entries[0].1
    else {
        panic!("the record's field is an `and`");
    };
    let Expr::BinaryOp { left, .. } = right.as_ref() else {
        panic!("the right operand is a comparison");
    };
    let Expr::Index { obj, .. } = left.as_ref() else {
        panic!("the comparison's left side is an index");
    };
    (right.id(), obj.id())
}

#[test]
fn t1_stmt_temp_index_base() {
    let (ast, facts) = common::facts_of(T1);
    let dump = alm::dump::render_shape(&facts, &ast);
    // Print / Expr statements scan with `Dies`, and the Index arm
    // always rescans obj and key with `Dies`: line 2 frees the ctor
    // the inlined `f` returns (born on line 1), lines 3 and 5 the ctor
    // each indexes or passes read-only. The two bindings' fn literals
    // plan no temp of their own.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [2, 3, 5]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 2),
        [site_born_at(&dump, 1)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 3),
        [site_born_at(&dump, 3)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 5),
        [site_born_at(&dump, 5)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_ir_skeleton("t1_stmt_temp_index_base.lua", T1);
}

#[test]
fn t2_ctor_escapes_into_binding() {
    let (ast, facts) = common::facts_of(T2);
    let dump = alm::dump::render_shape(&facts, &ast);
    // LocalDecl and Assignment scan with `Escapes`: a ctor that lands
    // in a binding is the binding's to free at root exit, never
    // a temp.
    assert!(section(&dump, "stmt-temp-frees").is_empty());
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_ir_skeleton("t2_ctor_escapes_into_binding.lua", T2);
}

#[test]
fn t3_index_base_scans_as_dies() {
    let (ast, facts) = common::facts_of(T3);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The Index arm hands its obj `Dies` whatever fate the statement
    // was scanned with — here `Escapes`, because the value lands in a
    // binding. Reading the binding back frees nothing.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [1]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 1),
        [site_born_at(&dump, 1)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_ir_skeleton("t3_index_base_scans_as_dies.lua", T3);
}

#[test]
fn t4_len_and_binary_operands() {
    let (ast, facts) = common::facts_of(T4);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A unary operand and a comparison's two sides scan with `Dies`:
    // the ctor under `#` dies with the length, the one compared
    // against `a` with the comparison. `a`'s own ctor escapes.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [1, 3]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 1),
        [site_born_at(&dump, 1)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 3),
        [site_born_at(&dump, 3)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_ir_skeleton("t4_len_and_binary_operands.lua", T4);
}

#[test]
fn t5_call_arg_fates() {
    let (ast, facts) = common::facts_of(T5);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A call argument takes the callee's parameter fate: `mv`'s
    // parameter moves, so line 3 frees nothing; `br` returns its
    // parameter and the argument is not a bare name — `Dies`; `st`'s
    // parameter is plain — `Dies`.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [5, 7]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 5),
        [site_born_at(&dump, 5)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 7),
        [site_born_at(&dump, 7)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_ir_skeleton("t5_call_arg_fates.lua", T5);
}

#[test]
fn t6_and_or_arm_law() {
    let (ast, facts) = common::facts_of(T6);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The statement scan never descends an `and`/`or`; the arm planner
    // keys each operand by its own expression — two per line here —
    // and frees the operand's ctor.
    assert!(section(&dump, "stmt-temp-frees").is_empty());
    let arms = temp_entries(&dump, "arm-temp-frees");
    let lines: Vec<u32> = arms.iter().map(|(line, _)| *line).collect();
    assert_eq!(lines, [1, 1, 2, 2]);
    for (line, sites) in &arms {
        assert_eq!(sites.len(), 1, "one site per operand — its own ctor");
        assert!(
            sites_born_at(&dump, *line).contains(&sites[0]),
            "line {line}'s operand frees a ctor born on that line"
        );
    }
    let mut freed: Vec<usize> = arms
        .iter()
        .flat_map(|(_, sites)| sites.iter().copied())
        .collect();
    freed.sort_unstable();
    freed.dedup();
    assert_eq!(freed.len(), 4, "the four operands free four distinct ctors");
    assert_ir_skeleton("t6_and_or_arm_law.lua", T6);
}

#[test]
fn t7_cond_temps() {
    let (ast, facts) = common::facts_of(T7);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A condition frees its temps where its value is consumed: the If
    // and the While are each keyed by their own statement. The branch
    // body and the loop body plan nothing.
    assert_eq!(temp_lines(&dump, "cond-temp-frees"), [1, 3]);
    assert_eq!(
        temp_sites_at(&dump, "cond-temp-frees", 1),
        [site_born_at(&dump, 1)]
    );
    assert_eq!(
        temp_sites_at(&dump, "cond-temp-frees", 3),
        [site_born_at(&dump, 3)]
    );
    assert!(section(&dump, "stmt-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_ir_skeleton("t7_cond_temps.lua", T7);
}

#[test]
fn t8_fn_bodies_replan_recursively() {
    let (ast, facts) = common::facts_of(T8);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A fn literal's body is re-planned recursively, so the nested
    // literal's print (line 3) and the outer body's (line 6) each free
    // the ctor they index.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [3, 6]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 3),
        [site_born_at(&dump, 3)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 6),
        [site_born_at(&dump, 6)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_ir_skeleton("t8_fn_bodies_replan_recursively.lua", T8);
}

#[test]
fn t9_deepfree_pruning() {
    let (ast, facts) = common::facts_of(T9);
    let dump = alm::dump::render_shape(&facts, &ast);
    // Two ctors share the line, so the sites come from the nodes. Both
    // operands scan with `Dies` and collect all four ctors — the outer
    // ones and the rows they hold; prune_deepfree_children then drops
    // every site another collected site deep-frees.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [1]);
    let Stmt::Print { exprs, .. } = &ast[0] else {
        panic!("the program is one print")
    };
    let Expr::BinaryOp { left, right, .. } = &exprs[0] else {
        panic!("it prints a comparison of two ctors")
    };
    fn row(side: &Expr) -> &Expr {
        match side {
            Expr::TableCtor { entries, .. } if entries.len() == 1 => &entries[0].1,
            _ => panic!("each side is a ctor holding one row"),
        }
    }
    let (outer_l, outer_r) = (left.as_ref(), right.as_ref());
    let (inner_l, inner_r) = (row(outer_l), row(outer_r));
    assert_eq!(
        facts.stmt_temp_frees.len(),
        1,
        "one key — the print statement"
    );
    let freed = facts
        .stmt_temp_frees
        .get(&ast[0].id())
        .expect("the print statement frees its temps");
    assert_eq!(freed.len(), 2, "exactly the two outer ctors survive");
    let freed_sites: Vec<usize> = freed.iter().map(|t| t.site).collect();
    assert!(freed_sites.contains(&site_of(&facts, outer_l.id())));
    assert!(freed_sites.contains(&site_of(&facts, outer_r.id())));
    assert!(
        !freed_sites.contains(&site_of(&facts, inner_l.id())),
        "the left row dies with its parent's deep free"
    );
    assert!(
        !freed_sites.contains(&site_of(&facts, inner_r.id())),
        "the right row dies with its parent's deep free"
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_ir_skeleton("t9_deepfree_pruning.lua", T9);
}

/// The sites an expression's arm entry frees — `None` when no entry
/// is keyed there.
fn arm_frees(facts: &ShapeFacts, operand: NodeId) -> Option<&[usize]> {
    facts.arm_temp_frees.get(&operand).map(Vec::as_slice)
}

#[test]
fn l1_control_arm_temp_under_record_ctor() {
    let (ast, facts) = common::facts_of(L1_CONTROL);
    let Stmt::LocalDecl { exprs, .. } = &ast[0] else {
        panic!("the program is one local declaration")
    };
    let (operand, ctor) = leased_arm(&exprs[0]);
    // The record escapes into the binding — no stmt temp — and the
    // `and` under its field is still arm-scanned: the right operand is
    // keyed, freeing the ctor it indexes.
    assert!(facts.stmt_temp_frees.is_empty());
    assert_eq!(
        arm_frees(&facts, operand),
        Some(&[site_of(&facts, ctor)][..])
    );
    assert_eq!(facts.arm_temp_frees.len(), 1);
    assert!(facts.cond_temp_frees.is_empty());
    assert_ir_skeleton("l1_control_arm_temp_under_record_ctor.lua", L1_CONTROL);
}

#[test]
fn l1_field_obj_arm_scan() {
    // The retired lease's assertion, ordinary now: the arm-temp
    // planner descends a Field's obj (S1), so the `and` arm frees the
    // ctor's site. The law's corpus case is
    // `cases/91_pin_field_obj_arm_scan.lua`.
    let (ast, facts) = common::facts_of(L1);
    let Stmt::LocalDecl { exprs, .. } = &ast[0] else {
        panic!("the program is one local declaration")
    };
    let Expr::Field { obj, .. } = &exprs[0] else {
        panic!("the initializer reads a field off a record ctor")
    };
    // The Field arm hands its obj `Dies`: the record itself is a stmt
    // temp of the declaration.
    let record = [site_of(&facts, obj.id())];
    let freed: Option<Vec<usize>> = facts
        .stmt_temp_frees
        .get(&ast[0].id())
        .map(|temps| temps.iter().map(|t| t.site).collect());
    assert_eq!(freed.as_deref(), Some(&record[..]));
    assert_eq!(facts.stmt_temp_frees.len(), 1);
    assert!(facts.cond_temp_frees.is_empty());
    let (operand, ctor) = leased_arm(obj);
    let site = [site_of(&facts, ctor)];
    assert_eq!(
        arm_frees(&facts, operand),
        Some(&site[..]),
        "the right operand of the `and` is arm-keyed, freeing its ctor's site"
    );
}

// — Scope death and the root drain. The
// programs keep their own line numbers: the pins name statements by
// line.

const S1: &str = "do
    local t = {}
    t[0] = 1
    print(t[0])
end
";

const S2: &str = "local i = 0
while i < 2 do
    local t = {}
    t[0] = i
    print(t[0])
    i = i + 1
end
";

const S3: &str = "if 1 < 2 then
    local t = {}
    t[0] = 1
    print(t[0])
end
";

const S4: &str = "local t = {5, 6}
local u = {7}
print(t[0] + u[0])
";

/// S5 with a second read of the row after its housing died.
const S6: &str = "local a = {{1, 2}, {3}}
do
    local t = {}
    t[0] = a[0]
    print(t[0][0])
end
print(a[0][0])
";

const S8: &str = "do
    local mix_base = {{9, 8}, {7}}
    local mix
    if 1 == 1 then mix = {99} else mix = mix_base[0] end
    print(mix[0])
end
";

const S9: &str = "local mix_base = {{9, 8}, {7}}
local mix
if 1 == 1 then mix = {99} else mix = mix_base[0] end
print(mix[0])
";

/// S5 on its own: the first five lines of S6.
const S5: &str = "local a = {{1, 2}, {3}}
do
    local t = {}
    t[0] = a[0]
    print(t[0][0])
end
";

/// One exit free as the dump renders it: the carrier, the site it
/// frees — a ctor site or a row ghost, printed raw — and its keeps.
#[derive(Debug, PartialEq)]
struct Freed {
    site: usize,
    carrier: String,
    keeps: Vec<String>,
}

/// One arm-split free as the dump renders it. `at` is the scope key —
/// the owning statement's line and its arm — on a do-exit entry, and
/// `None` on the root drain's.
#[derive(Debug, PartialEq)]
struct ArmSplit {
    at: Option<(u32, u8)>,
    carrier: String,
    tag: String,
    nothing_on: bool,
    keeps: Vec<String>,
}

/// An entry line split at its `keeps:` field: what precedes it, and
/// the keeps as rendered (names, `ghost N`) — empty when none.
fn keeps_field(line: &str) -> (&str, Vec<String>) {
    let (head, keeps) = line
        .trim()
        .rsplit_once("keeps:")
        .unwrap_or_else(|| panic!("not an exit-fate entry: {line:?}"));
    let keeps = keeps.trim();
    (
        head.trim_end(),
        if keeps.is_empty() {
            Vec::new()
        } else {
            keeps.split(", ").map(str::to_string).collect()
        },
    )
}

/// A do-exit entry — `  @line L arm K site S carrier keeps: …` — as
/// the scope's line, its arm, and the free.
fn do_exit_entry(line: &str) -> (u32, u8, Freed) {
    let (head, keeps) = keeps_field(line);
    let (scope, rest) = head
        .strip_prefix("@line ")
        .and_then(|rest| rest.split_once(" arm "))
        .unwrap_or_else(|| panic!("not a do-exit entry: {line:?}"));
    let (arm, rest) = rest.split_once(" site ").expect("the freed site");
    let (site, carrier) = rest.split_once(' ').expect("the carrier");
    (
        scope.parse().expect("a line number"),
        arm.parse().expect("an arm"),
        Freed {
            site: site.parse().expect("a site id"),
            carrier: carrier.to_string(),
            keeps,
        },
    )
}

/// A root-drain entry — `  site S carrier keeps: …`.
fn root_exit_entry(line: &str) -> Freed {
    let (head, keeps) = keeps_field(line);
    let (site, carrier) = head
        .strip_prefix("site ")
        .and_then(|rest| rest.split_once(' '))
        .unwrap_or_else(|| panic!("not a root-exit entry: {line:?}"));
    Freed {
        site: site.parse().expect("a site id"),
        carrier: carrier.to_string(),
        keeps,
    }
}

/// An arm-split entry — `[`@line L arm K `]carrier tag T
/// nothing_on=B keeps: …`: the scope key on a do-exit entry, none on
/// the root drain's.
fn arm_split_entry(line: &str) -> ArmSplit {
    let (head, keeps) = keeps_field(line);
    let (at, rest) = match head.strip_prefix("@line ") {
        Some(rest) => {
            let (scope, rest) = rest.split_once(" arm ").expect("the scope's arm");
            let (arm, rest) = rest.split_once(' ').expect("the carrier");
            (
                Some((
                    scope.parse().expect("a line number"),
                    arm.parse().expect("an arm"),
                )),
                rest,
            )
        }
        None => (None, head),
    };
    let (carrier, rest) = rest.split_once(" tag ").expect("the join's tag");
    let (tag, nothing_on) = rest.split_once(" nothing_on=").expect("nothing_on");
    ArmSplit {
        at,
        carrier: carrier.to_string(),
        tag: tag.to_string(),
        nothing_on: nothing_on.parse().expect("a bool"),
        keeps,
    }
}

/// The do-exit frees under the scope at `line`, arm `arm` — empty
/// when that scope frees nothing (its key then prints no line).
fn do_exit_at(dump: &str, line: u32, arm: u8) -> Vec<Freed> {
    section(dump, "do-exit-frees")
        .iter()
        .filter_map(|entry| do_exit_entry(entry).into())
        .filter(|(at, k, _)| *at == line && *k == arm)
        .map(|(_, _, f)| f)
        .collect()
}

/// The root drain's frees, in name order.
fn root_exit(dump: &str) -> Vec<Freed> {
    section(dump, "root-exit-frees")
        .iter()
        .map(|entry| root_exit_entry(entry))
        .collect()
}

/// The arm-split frees under the scope at `line`, arm `arm`.
fn arm_do_exit_at(dump: &str, line: u32, arm: u8) -> Vec<ArmSplit> {
    section(dump, "arm-do-exit-frees")
        .iter()
        .map(|entry| arm_split_entry(entry))
        .filter(|split| split.at == Some((line, arm)))
        .collect()
}

/// The root drain's arm-split frees.
fn arm_root(dump: &str) -> Vec<ArmSplit> {
    section(dump, "arm-root-exit-frees")
        .iter()
        .map(|entry| arm_split_entry(entry))
        .collect()
}

/// A `local x = <expr>` statement's initializer.
fn initializer(stmt: &Stmt) -> &Expr {
    let Stmt::LocalDecl { exprs, .. } = stmt else {
        panic!("the statement is a local declaration")
    };
    &exprs[0]
}

/// The row ghosts a store at `line` houses — its row of the
/// `store-ghost-keeps` section.
fn ghosts_housed_at(dump: &str, line: u32) -> Vec<usize> {
    section(dump, "store-ghost-keeps")
        .iter()
        .filter_map(|row| {
            let (at, list) = row.trim().strip_prefix("@line ")?.split_once(" ghosts [")?;
            (at.parse::<u32>() == Ok(line)).then(|| {
                list.strip_suffix(']')
                    .expect("the ghost list closes")
                    .split(' ')
                    .filter(|g| !g.is_empty())
                    .map(|g| g.parse().expect("a ghost id"))
                    .collect::<Vec<_>>()
            })
        })
        .flatten()
        .collect()
}

#[test]
fn s1_do_plain_free() {
    let (ast, facts) = common::facts_of(S1);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A block's death plans its innermost scope — the Do's own — after
    // the body walk and before the pop: `t` dies there with its one
    // ctor, nothing kept. The root scope holds only `arg`, whose alias
    // is a root site and is filtered, so the drain frees nothing.
    assert!(
        matches!(&ast[0], Stmt::Do { .. }),
        "the program is one do block"
    );
    assert_eq!(facts.do_exit_frees.len(), 1, "one scope key — the block's");
    assert!(facts.do_exit_frees.contains_key(&(ast[0].id(), 0)));
    assert_eq!(
        do_exit_at(&dump, 1, 0),
        [Freed {
            site: site_born_at(&dump, 2),
            carrier: "t".into(),
            keeps: Vec::new(),
        }]
    );
    assert!(root_exit(&dump).is_empty());
    assert!(facts.root_exit_frees.is_empty());
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (1, 0));
    assert_ir_skeleton("s1_do_plain_free.lua", S1);
}

#[test]
fn s2_while_body_scope_free() {
    let (ast, facts) = common::facts_of(S2);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The While arm plans inside `with_scope`, on every trip of the
    // latch loop: each trip re-plans the body scope under the one key
    // `(While, 0)`, and the insert replaces, so one fact stands. `i`
    // is a value kind: the root drain skips it.
    assert!(matches!(&ast[1], Stmt::While { .. }));
    assert_eq!(
        facts.do_exit_frees.len(),
        1,
        "one scope key — the loop body's"
    );
    assert!(facts.do_exit_frees.contains_key(&(ast[1].id(), 0)));
    assert_eq!(
        do_exit_at(&dump, 2, 0),
        [Freed {
            site: site_born_at(&dump, 3),
            carrier: "t".into(),
            keeps: Vec::new(),
        }]
    );
    assert!(root_exit(&dump).is_empty());
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (1, 0));
    assert_ir_skeleton("s2_while_body_scope_free.lua", S2);
}

#[test]
fn s3_if_arm_scope_free() {
    let (ast, facts) = common::facts_of(S3);
    let dump = alm::dump::render_shape(&facts, &ast);
    // Each arm is its own scope, planned as it closes: the then arm
    // (k = 0) frees `t`; the else arm (k = 1) owns nothing, and its key
    // still lands — with an empty list, which prints no line, so that
    // half reads off the map.
    assert!(matches!(&ast[0], Stmt::If { .. }));
    assert_eq!(
        do_exit_at(&dump, 1, 0),
        [Freed {
            site: site_born_at(&dump, 2),
            carrier: "t".into(),
            keeps: Vec::new(),
        }]
    );
    assert!(
        facts
            .do_exit_frees
            .get(&(ast[0].id(), 1))
            .is_some_and(|frees| frees.is_empty()),
        "the else arm's key lands with an empty list"
    );
    assert_eq!(
        facts.do_exit_frees.len(),
        2,
        "the then arm and the else arm"
    );
    assert!(root_exit(&dump).is_empty());
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (1, 0));
    assert_ir_skeleton("s3_if_arm_scope_free.lua", S3);
}

#[test]
fn s4_root_drain() {
    let (ast, facts) = common::facts_of(S4);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The root drain plans scope 0 once the walk is done: every
    // binding with a non-root alias frees, in name order (the dying
    // scope is a BTreeMap) — `t` then `u` — each with nothing kept. No
    // inner scope died on the way, so the do-exit map is empty.
    assert!(facts.do_exit_frees.is_empty());
    assert_eq!(
        root_exit(&dump),
        [
            Freed {
                site: site_born_at(&dump, 1),
                carrier: "t".into(),
                keeps: Vec::new(),
            },
            Freed {
                site: site_born_at(&dump, 2),
                carrier: "u".into(),
                keeps: Vec::new(),
            },
        ]
    );
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (2, 2));
    assert_ir_skeleton("s4_root_drain.lua", S4);
}

#[test]
fn s5_housed_origin_defers_fire_with_keeps() {
    let (ast, facts) = common::facts_of(S5);
    let dump = alm::dump::render_shape(&facts, &ast);
    let Stmt::Do { body, .. } = &ast[1] else {
        panic!("the program ends in a do block")
    };
    let a = site_of(&facts, initializer(&ast[0]).id());
    let t = site_of(&facts, initializer(&body[0]).id());
    let [ghost] = ghosts_housed_at(&dump, 4)[..] else {
        panic!("the store on line 4 houses one row")
    };
    // The store `t[0] = a[0]` houses the row ghost in `t`: it links
    // the row's site into t's `row_links`; t's own aliases stay its one
    // ctor, so nothing is mixed and nothing defers.
    // `housed_in_release` answers two different sets. At the block's
    // death t's release finds the ghost's base in t's *housing*: the
    // ghost is claimed, not spared, and t's free carries no keep. At
    // the root drain a's release set holds the row's site while a
    // houses nothing: the same ghost is *spared*, and a's free carries
    // it as its one keep. The block frees `t` alone — `a` is a root
    // binding — and the drain frees `a`.
    assert_eq!(
        do_exit_at(&dump, 2, 0),
        [Freed {
            site: t,
            carrier: "t".into(),
            keeps: Vec::new(),
        }]
    );
    assert_eq!(facts.do_exit_frees.len(), 1);
    assert_eq!(
        root_exit(&dump),
        [Freed {
            site: a,
            carrier: "a".into(),
            keeps: vec![format!("ghost {ghost}")],
        }]
    );
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (2, 1));
    assert_ir_skeleton("s5_housed_origin_defers_fire_with_keeps.lua", S5);
}

#[test]
fn s6_scope_exit_claim_read_refused() {
    // The refusal the claim buys: after the block dies, the row `a[0]`
    // was released with its housing `t` (S5's claim), so reading it
    // through `a` again is a read of a claimed ghost.
    const REFUSED: &str = "line 7: Lifetime Error: this row was already released with its \
                           housing — read it through the housing's cell before it drops";
    let (ast, facts) = common::facts_with_diagnostics(S6);
    let refusals: Vec<String> = facts.diagnostics.iter().map(|d| d.render()).collect();
    assert_eq!(refusals, [REFUSED], "S6 is refused, once, at the read");
    // The exit planners ran all the same — they ride the tail whatever
    // the walk's outcome: the block's free of `t` and the drain's of
    // `a`, as in S5.
    let dump = alm::dump::render_shape(&facts, &ast);
    let Stmt::Do { body, .. } = &ast[1] else {
        panic!("the program's second statement is the do block")
    };
    let t = site_of(&facts, initializer(&body[0]).id());
    assert_eq!(
        do_exit_at(&dump, 2, 0)
            .iter()
            .map(|f| (f.site, f.carrier.as_str(), f.keeps.is_empty()))
            .collect::<Vec<_>>(),
        [(t, "t", true)]
    );
    let root = root_exit(&dump);
    assert_eq!(root.len(), 1);
    assert_eq!(root[0].carrier, "a");
    assert_eq!(
        root[0].keeps.len(),
        1,
        "a's free spares the housed row ghost, as in S5"
    );
    // The canonical path (front → splice → walk + checker → gate)
    // refuses with the same line.
    match analyze_with_lever(
        "s6_scope_exit_claim_read_refused.lua".into(),
        S6.into(),
        true,
    ) {
        Err((_stage, text)) => assert_eq!(text, REFUSED),
        Ok(dump) => panic!("the pipeline accepts S6:\n{dump}"),
    }
}

#[test]
fn s8_arm_split_do_exit() {
    let (ast, facts) = common::facts_of(S8);
    let dump = alm::dump::render_shape(&facts, &ast);
    let Stmt::Do { body, .. } = &ast[0] else {
        panic!("the program is one do block")
    };
    let Stmt::If { .. } = &body[2] else {
        panic!("the block's third statement is the if")
    };
    let mix_base = site_of(&facts, initializer(&body[0]).id());
    // The If joins `mix` mixed — `{99}` on the then arm, the row
    // `mix_base[0]` on the else arm — so at the block's death
    // `plan_mixed` reads the arms back: the then arm owns a fresh
    // ctor and never defers; the else arm's row has its origin in
    // `mix_base`, still live, so it defers. One deferring arm and one
    // firing arm is the split: the free rides the join's tag, it is
    // `nothing_on` the then arm (the tag's false), and keeps nothing —
    // `mix_base` borrows none of the fresh ctor. The binding is pushed
    // housed and skipped: the block's own free is `mix_base`'s.
    assert_eq!(
        arm_do_exit_at(&dump, 1, 0),
        [ArmSplit {
            at: Some((1, 0)),
            carrier: "mix".into(),
            tag: "if @line 4".into(),
            nothing_on: false,
            keeps: Vec::new(),
        }]
    );
    assert_eq!(facts.arm_do_exit_frees.len(), 1);
    assert_eq!(
        do_exit_at(&dump, 1, 0),
        [Freed {
            site: mix_base,
            carrier: "mix_base".into(),
            keeps: Vec::new(),
        }]
    );
    // The If inside the block owns two arm scopes of its own. Each
    // assigns to `mix`, a binding of the block, so each dies owning
    // nothing: its key lands with an empty list.
    assert_eq!(
        facts.do_exit_frees.len(),
        3,
        "the block and the if's two arms — no other scope died"
    );
    for arm in [0, 1] {
        assert!(
            facts
                .do_exit_frees
                .get(&(body[2].id(), arm))
                .is_some_and(|frees| frees.is_empty()),
            "the if's arm {arm} frees nothing"
        );
    }
    assert!(root_exit(&dump).is_empty());
    assert!(facts.arm_root_exit_frees.is_empty());
    // The tag the split rides is the join's own fact.
    assert_eq!(section(&dump, "join-tags"), ["  @line 4 -> false"]);
    let mine = count_exit_families(&facts);
    assert_eq!((mine.arm_split, mine.do_exit, mine.root_exit), (1, 1, 0));
    // The arm-split lists' one do-exit witness:
    // the phi'd carrier freed by the arm map, on the join's edge.
    assert_ir_skeleton("s8_arm_split_do_exit.lua", S8);
}

#[test]
fn s9_arm_split_root() {
    let (ast, facts) = common::facts_of(S9);
    let dump = alm::dump::render_shape(&facts, &ast);
    let mix_base = site_of(&facts, initializer(&ast[0]).id());
    let Stmt::If { .. } = &ast[2] else {
        panic!("the program's third statement is the if")
    };
    // The same join at the root: the drain finds `mix` mixed and
    // splits it — `nothing_on` the then arm, keeping nothing — and
    // frees `mix_base` plainly.
    assert_eq!(
        arm_root(&dump),
        [ArmSplit {
            at: None,
            carrier: "mix".into(),
            tag: "if @line 3".into(),
            nothing_on: false,
            keeps: Vec::new(),
        }]
    );
    assert_eq!(facts.arm_root_exit_frees.len(), 1);
    assert_eq!(
        root_exit(&dump),
        [Freed {
            site: mix_base,
            carrier: "mix_base".into(),
            keeps: Vec::new(),
        }]
    );
    // The If's two arm scopes died owning nothing (as in S8): their
    // keys land with empty lists and print no line.
    assert_eq!(facts.do_exit_frees.len(), 2, "the if's two arms");
    for arm in [0, 1] {
        assert!(
            facts
                .do_exit_frees
                .get(&(ast[2].id(), arm))
                .is_some_and(|frees| frees.is_empty()),
            "the if's arm {arm} frees nothing"
        );
    }
    assert!(facts.arm_do_exit_frees.is_empty());
    assert_eq!(section(&dump, "join-tags"), ["  @line 3 -> false"]);
    let mine = count_exit_families(&facts);
    assert_eq!((mine.arm_split, mine.do_exit, mine.root_exit), (1, 1, 1));
    // The arm-split lists' one root-drain witness.
    assert_ir_skeleton("s9_arm_split_root.lua", S9);
}

// — The return and break edges. The
// programs keep their own line numbers, as the scope-death and
// root-drain programs do.

/// E2: a return at the root — no fn entry, the boundary.
const E2: &str = "local t = {1}
local u = {2}
return t
";

/// E4: a break inside a loop body that owns a ctor.
const E4: &str = "local i = 0
while i < 3 do
    local child = {i}
    if i == 1 then break end
    i = i + 1
end
";

/// E5: a table-typed return reading through a ctor base.
const E5: &str = "local g = function() return ({{1}})[0] end
local r = g()
print(r[0])
";

/// E6: a scalar return whose value reads a ctor.
const E6: &str = "local g = function() return ({4})[0] end
print(g())
";

/// E8: a fn literal declared by a `local`.
const E8: &str = "local f = function(c)
    local m = {3}
    print(m[0])
end
f(0)
";

/// E9: a fn literal assigned to a declared name.
const E9: &str = "local f
f = function()
    local m = {3}
    print(m[0])
end
f()
";

/// An edge entry — `  @line L site S carrier keeps: …` — as the
/// statement's line and the free.
fn edge_entry(line: &str) -> (u32, Freed) {
    let (head, keeps) = keeps_field(line);
    let (at, rest) = head
        .strip_prefix("@line ")
        .and_then(|rest| rest.split_once(" site "))
        .unwrap_or_else(|| panic!("not an edge entry: {line:?}"));
    let (site, carrier) = rest.split_once(' ').expect("the carrier");
    (
        at.parse().expect("a line number"),
        Freed {
            site: site.parse().expect("a site id"),
            carrier: carrier.to_string(),
            keeps,
        },
    )
}

/// The frees of one edge list — `ret-path-frees`,
/// `break-path-frees`, `ret-path-keep-frees` — keyed by the statement
/// at `line`: empty when that statement plans none there. The edge
/// planners never mint an empty list, so an unplanned edge prints no
/// line.
fn edge_at(dump: &str, list: &str, line: u32) -> Vec<Freed> {
    section(dump, list)
        .iter()
        .filter_map(|entry| edge_entry(entry).into())
        .filter(|(at, _)| *at == line)
        .map(|(_, f)| f)
        .collect()
}

/// A corpus case's text.
fn case(name: &str) -> String {
    std::fs::read_to_string(cases_dir().join(name))
        .unwrap_or_else(|e| panic!("{name} unreadable: {e}"))
}

#[test]
fn e1_return_path_frees() {
    // The corpus twin, and counts only — a nine-return program's
    // law-derived contents are not worth hand-deriving. Its census
    // reads: one bare return that frees what it leaves behind, two
    // returns inside a fn that carry their reached binding to the
    // caller, and one scalar return that mints the stmt temp its value
    // reads (a shape the temp-fate programs do not mint).
    let text = case("29_pin_return_path_frees.lua");
    let (_, facts) = common::facts_of(&text);
    let mine = count_exit_families(&facts);
    assert_eq!(
        (mine.ret_path, mine.ret_keep, mine.stmt_temp, mine.root_exit),
        (1, 3, 2, 1),
        "alm's four families on 29_pin_return_path_frees"
    );
    assert_eq!(mine.do_exit, 3, "two scope deaths and the root drain");
}

#[test]
fn e2_boundary_return() {
    let (ast, facts) = common::facts_of(E2);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A return with no fn entry is the boundary: the scopes from the
    // entry outward — the root scope alone — re-plan, and every keep
    // clears (the host owns the artifact's exit). The frees then split
    // by reach: `t`'s alias is what the return hands out, so `t`'s row
    // renders in the keep lane and `u`'s in the plain lane (O5: the
    // walk's two lists arbitrated into one section, the lane riding
    // the row).
    assert!(
        matches!(&ast[2], Stmt::Return { .. }),
        "the program returns at its root"
    );
    let mut rows = edge_at(&dump, "exit-edge-frees", 3);
    rows.sort_by(|a, b| a.site.cmp(&b.site));
    assert_eq!(
        rows,
        [
            Freed {
                site: site_born_at(&dump, 1),
                carrier: "t".into(),
                keeps: Vec::new(),
            },
            Freed {
                site: site_born_at(&dump, 2),
                carrier: "u".into(),
                keeps: Vec::new(),
            },
        ]
    );
    // A returned name reads through no ctor, so there is no base to
    // keep; and nothing else in the program returns or breaks.
    assert!(
        section(&dump, "ret-path-keep-temps").is_empty(),
        "a returned name has no ctor base:\n{}",
        dump
    );
    assert_eq!(facts.exit_edge_frees.len(), 1, "one key — the return's");
    let mine = count_exit_families(&facts);
    assert_eq!((mine.ret_path, mine.ret_keep), (1, 1));
    assert_ir_skeleton("e2_boundary_return.lua", E2);
}

#[test]
fn e4_break_path() {
    let (ast, facts) = common::facts_of(E4);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The break plans the scopes from the loop entry outward with the
    // plan's arm split off: the `if`'s then arm — a scope of its own,
    // owning nothing — and the loop body, where `child` was born. A
    // break hands nothing out, so there is no reach to split by: plain
    // frees only.
    //
    // (The break is the program's fourth line. The lines come off the
    // statements here, not off a hand count.)
    let Stmt::While { body, .. } = &ast[1] else {
        panic!("the program's second statement is the loop")
    };
    let Stmt::If { then_body, .. } = &body[1] else {
        panic!("the loop body's second statement is the test")
    };
    let [Stmt::Break { .. }] = then_body.as_slice() else {
        panic!("the then arm is the break alone")
    };
    let (born, at) = (body[0].loc().line, then_body[0].loc().line);
    assert_eq!(
        (born, at),
        (3, 4),
        "`child` is declared on line 3 and the break is line 4"
    );
    assert_eq!(
        edge_at(&dump, "exit-edge-frees", at),
        [Freed {
            site: site_born_at(&dump, born),
            carrier: "child".into(),
            keeps: Vec::new(),
        }]
    );
    assert_eq!(facts.exit_edge_frees.len(), 1, "one key — the break's");
    assert!(section(&dump, "ret-path-keep-temps").is_empty());
    let mine = count_exit_families(&facts);
    assert_eq!(mine.ret_path, 1);
    assert_ir_skeleton("e4_break_path.lua", E4);
}

#[test]
fn e4_twin_corpus_break_on_inclusive_limit() {
    // The corpus twin, under its own flags (base 1, inclusive limit)
    // and through the canonical path: the loop's `break` on line 13
    // leaves the loop body owning `child` — one break-path entry,
    // freeing a ctor born with `child` on line 12.
    const NAME: &str = "for_inclusive_base1_break_on_inclusive_limit.lua";
    let text = case(NAME);
    let dump = match analyze_with_lever(NAME.into(), text.clone(), true) {
        Ok(dump) => dump,
        Err((_stage, refusal)) => panic!("the pipeline refuses the case: {refusal}"),
    };
    let entries: Vec<(u32, Freed)> = section(&dump, "exit-edge-frees")
        .iter()
        .map(|line| edge_entry(line))
        .collect();
    assert_eq!(entries.len(), 1, "one break-path entry — the loop's break");
    let (at, freed) = &entries[0];
    assert_eq!(*at, 13, "keyed by the loop's break");
    assert_eq!(freed.carrier, "child");
    assert!(freed.keeps.is_empty());
    assert!(
        sites_born_at(&dump, 12).contains(&freed.site),
        "the break frees a ctor born with `child` on line 12: {}",
        freed.site
    );
}

#[test]
fn e5_return_keep_temps_ctor_base() {
    let (ast, facts) = common::facts_of(E5);
    let dump = alm::dump::render_shape(&facts, &ast);
    let Stmt::LocalDecl { exprs, .. } = &ast[0] else {
        panic!("the program declares g")
    };
    let Expr::Function { body, .. } = &exprs[0] else {
        panic!("g is a function literal")
    };
    let [
        Stmt::Return {
            value: Some(value), ..
        },
    ] = body.as_slice()
    else {
        panic!("g's body is one return of a value")
    };
    let Expr::Index { .. } = value else {
        panic!("the return reads through an index")
    };
    // A table-typed return kept its value's ctor *bases* as rpkt rows;
    // O7 retires the transport: the base renders as the DERIVED
    // keep-lane row at the return edge (the solve's own record — the
    // twin pin own_o7_derived_keep_temps_render_the_ctor_base holds
    // the row), and the section and the map are gone. The ret_keep
    // census survives re-keyed: it counts the keep-lane rows, and the
    // derived row rides the keep lane.
    assert!(
        section(&dump, "ret-path-keep-temps").is_empty(),
        "the rpkt transport retired:\n{}",
        dump
    );
    assert!(
        section(&dump, "stmt-temp-frees").is_empty(),
        "the base is kept, not freed as a temp:\n{}",
        dump
    );
    let mine = count_exit_families(&facts);
    assert_eq!(mine.ret_keep, 1);
    assert_ir_skeleton("e5_return_keep_temps_ctor_base.lua", E5);
}

#[test]
fn e6_scalar_return_temps() {
    let (ast, facts) = common::facts_of(E6);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A scalar return keeps no bases; its temps are statement temps.
    // The value is collected with `Escapes`, and the Index arm hands
    // its obj `Dies` whatever fate it was given — so `{4}` is a temp,
    // keyed by the return statement itself, from `plan_return_exits`.
    assert!(matches!(&ast[0], Stmt::LocalDecl { .. }));
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [1]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 1),
        [site_born_at(&dump, 1)]
    );
    assert!(section(&dump, "ret-path-keep-temps").is_empty());
    let mine = count_exit_families(&facts);
    assert_eq!(mine.stmt_temp, 1);
    assert_ir_skeleton("e6_scalar_return_temps.lua", E6);
}

#[test]
fn e8_fn_scope_exit_localdecl() {
    let (ast, facts) = common::facts_of(E8);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A value statement mints k = 2 for its fn literal. At the body's
    // death the fn-body site plans the innermost scope after the body
    // walk: `m` dies there with its one ctor, nothing kept. Neither
    // control arm (k = 0, k = 1) is this literal's key.
    assert!(matches!(&ast[0], Stmt::LocalDecl { .. }));
    assert_eq!(
        do_exit_at(&dump, 1, 2),
        [Freed {
            site: site_born_at(&dump, 2),
            carrier: "m".into(),
            keeps: Vec::new(),
        }]
    );
    for arm in [0, 1] {
        assert!(
            do_exit_at(&dump, 1, arm).is_empty(),
            "arm {arm} is not the literal's key"
        );
    }
    assert_eq!(
        facts.do_exit_frees.len(),
        1,
        "one scope key — the fn body's"
    );
    assert!(facts.do_exit_frees.contains_key(&(ast[0].id(), 2)));
    assert_eq!(
        section(&dump, "fn-scope-keys"),
        ["  fn @line 1 -> (@line 1, arm 2)"]
    );
    let mine = count_exit_families(&facts);
    assert_eq!(mine.do_exit, 1);
    assert_ir_skeleton("e8_fn_scope_exit_localdecl.lua", E8);
}

#[test]
fn e9_fn_scope_exit_assignment() {
    let (ast, facts) = common::facts_of(E9);
    let dump = alm::dump::render_shape(&facts, &ast);
    // E8's literal assigned to a declared name instead: an Assignment
    // mints the same k = 2, from the statement's own line.
    assert!(matches!(&ast[1], Stmt::Assignment { .. }));
    assert_eq!(
        do_exit_at(&dump, 2, 2),
        [Freed {
            site: site_born_at(&dump, 3),
            carrier: "m".into(),
            keeps: Vec::new(),
        }]
    );
    for arm in [0, 1] {
        assert!(
            do_exit_at(&dump, 2, arm).is_empty(),
            "arm {arm} is not the literal's key"
        );
    }
    assert_eq!(
        facts.do_exit_frees.len(),
        1,
        "one scope key — the fn body's"
    );
    assert!(facts.do_exit_frees.contains_key(&(ast[1].id(), 2)));
    assert_eq!(
        section(&dump, "fn-scope-keys"),
        ["  fn @line 2 -> (@line 2, arm 2)"]
    );
    let mine = count_exit_families(&facts);
    assert_eq!(mine.do_exit, 1);
    assert_ir_skeleton("e9_fn_scope_exit_assignment.lua", E9);
}

// — The IR skeletons. The facts above are
// the law's half; the skeleton is the lowerer's: alm's lowering of the
// pin's own source must project to the same canonical skeleton as the
// frozen row. Each row below was frozen only after a line-by-line
// reading confirmed every line against the pin's law — the arm frees,
// the keeps, the scope deaths, the ret and break edges the facts half
// asserts are the frees the skeleton shows.
//
// Three programs have no row: S6 never lowers (the checker refuses the
// read-after-death — the pin above IS the refusal, byte-exact); L1 is
// the lease (its frozen skeleton carries the bug — pinning it would
// pass the bug as green and double the suite's one lease); and the two
// corpus twins are locked cases the lock-skeleton tests already own.

/// The pin's IR half: alm's lowering, projected, must equal the frozen
/// skeleton row. The three-case failure detail is the lock-skeleton
/// test's, in miniature.
fn assert_ir_skeleton(name: &str, text: &str) {
    let want = pin_skeleton(name);
    let program = match lowered(name.to_string(), text.to_string(), true) {
        Ok(program) => program,
        Err((stage, msg)) => panic!("{name}: the pin program refused at {stage:?}: {msg}"),
    };
    let got = ir_skeleton(&program);
    if got == want {
        return;
    }
    for (i, (a, b)) in got.lines.iter().zip(want.lines.iter()).enumerate() {
        if a != b {
            panic!("{name}: first differing skeleton line {i}:\n  alm   : {a}\n  oracle: {b}");
        }
    }
    if got.lines.len() != want.lines.len() {
        panic!(
            "{name}: skeleton line counts differ: alm {}, oracle {}",
            got.lines.len(),
            want.lines.len()
        );
    }
    panic!(
        "{name}: the skeleton lines are equal but the counters drift —\n  \
         alm   : (calls {}, brs {}, rets {}, phis {}) {:?}\n  \
         oracle: (calls {}, brs {}, rets {}, phis {}) {:?}",
        got.calls,
        got.brs,
        got.rets,
        got.phis,
        got.symbols,
        want.calls,
        want.brs,
        want.rets,
        want.phis,
        want.symbols,
    );
}

/// Builds the frozen skeleton: the counters and the symbol map are
/// derived from the lines the way the reader mints them — a line and
/// its count move together by construction.
fn skeleton_of(lines: &[&str]) -> common::Skeleton {
    let mut sk = common::Skeleton::default();
    for line in lines {
        let mut words = line.split_whitespace();
        match words.next() {
            Some("call") => {
                sk.calls += 1;
                let sym = words.next().expect("a call names its symbol");
                *sk.symbols
                    .entry(sym.trim_start_matches('@').to_string())
                    .or_default() += 1;
            }
            Some("br") => sk.brs += 1,
            Some("ret") => sk.rets += 1,
            Some("phi") => sk.phis += 1,
            other => panic!("not a canonical skeleton line: {other:?} in {line:?}"),
        }
        sk.lines.push(line.to_string());
    }
    // The datums: no pin program pools a string, and none crosses the
    // boundary, so every frozen row below carries these defaults.
    sk.strreg = None;
    sk.arg_kind = Some(alm::abi::ALM_ARG_NONE);
    sk
}

/// The frozen skeletons, keyed by the pin's case name.
fn pin_skeleton(name: &str) -> common::Skeleton {
    let lines: &[&str] = match name {
        "t1_stmt_temp_index_base.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 1",
            "call @alm_tbl_set %v4 1 2",
            "br %b1",
            "phi %v10 %v4 %b0 null %b2",
            "call @alm_tbl_has %v12 %v10 0",
            "br %v14 %b3 %b4",
            "br %b1",
            "call @alm_tbl_get %v15 %v10 0 8",
            "call @alm_any_from_int %v16 %v15",
            "br %b5",
            "br %b5",
            "phi %v2 %v16 %b3 %v17 %b4",
            "call @alm_any_print %v2 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v4",
            "call @alm_tbl_new %v19 8 0",
            "call @alm_tbl_set %v19 0 3",
            "call @alm_tbl_set %v19 1 4",
            "call @alm_tbl_has %v25 %v19 0",
            "br %v27 %b6 %b7",
            "call @alm_tbl_get %v28 %v19 0 8",
            "call @alm_any_from_int %v29 %v28",
            "br %b8",
            "br %b8",
            "phi %v18 %v29 %b6 %v30 %b7",
            "call @alm_any_print %v18 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v19",
            "call @alm_tbl_new %v33 8 0",
            "call @alm_tbl_set %v33 0 9",
            "call @alm_tbl_set %v33 1 8",
            "call @alm_tbl_has %v41 %v33 0",
            "br %v43 %b9 %b10",
            "call @alm_tbl_get %v44 %v33 0 8",
            "call @alm_any_from_int %v45 %v44",
            "br %b11",
            "br %b11",
            "phi %v38 %v45 %b9 %v46 %b10",
            "call @alm_any_print %v38 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v33",
            "ret null",
        ],
        "t2_ctor_escapes_into_binding.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v1 8 0",
            "call @alm_tbl_set %v1 0 1",
            "call @alm_tbl_set %v1 1 2",
            "call @alm_tbl_new %v6 8 0",
            "call @alm_tbl_set %v6 0 3",
            "call @alm_tbl_new %v9 8 0",
            "call @alm_tbl_set %v9 0 4",
            "call @alm_tbl_free %v1",
            "call @alm_tbl_get_trap %v13 %v9 0 8",
            "call @alm_tbl_get_trap %v16 %v6 0 8",
            "call @alm_print_int %v12",
            "call @alm_print_nl",
            "call @alm_tbl_free %v9",
            "call @alm_tbl_free %v6",
            "ret null",
        ],
        "t3_index_base_scans_as_dies.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_get %v1 %v2 0 8",
            "call @alm_tbl_free %v2",
            "call @alm_print_int %v1",
            "call @alm_print_nl",
            "ret null",
        ],
        "t4_len_and_binary_operands.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 10",
            "call @alm_tbl_set %v2 1 20",
            "call @alm_tbl_len %v1 %v2",
            "call @alm_print_int %v1",
            "call @alm_print_nl",
            "call @alm_tbl_free %v2",
            "call @alm_tbl_new %v7 1 12",
            "call @alm_tbl_new %v10 1 12",
            "call @alm_print_bool %v8",
            "call @alm_print_nl",
            "call @alm_tbl_free %v10",
            "call @alm_tbl_free %v7",
            "ret null",
        ],
        "t5_call_arg_fates.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 9",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_new %v6 8 138",
            "call @alm_tbl_set_row %v6 0 %v1",
            "call @alm_tbl_new %v10 8 0",
            "call @alm_tbl_set %v10 0 7",
            "call @alm_tbl_set %v10 1 8",
            "call @alm_tbl_get %v17 %v6 0 8",
            "call @alm_tbl_set_row %v17 1 %v10",
            "call @alm_tbl_new %v23 8 0",
            "call @alm_tbl_set %v23 0 5",
            "br %b1",
            "phi %v28 %v23 %b0 null %b2",
            "call @alm_tbl_free %v23",
            "call @alm_tbl_new %v31 8 0",
            "call @alm_tbl_set %v31 9 1",
            "call @alm_tbl_free %v31",
            "call @alm_tbl_free %v6",
            "ret null",
            "br %b1",
        ],
        "t6_and_or_arm_law.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v3 8 0",
            "call @alm_tbl_set %v3 0 1",
            "call @alm_tbl_has %v8 %v3 0",
            "br %v10 %b1 %b2",
            "call @alm_tbl_get %v11 %v3 0 8",
            "br %b3",
            "br %b3",
            "phi %v2 %v12 %b1 0 %b2",
            "call @alm_tbl_free %v3",
            "br %v2 %b4 %b5",
            "call @alm_tbl_new %v15 8 0",
            "call @alm_tbl_set %v15 0 2",
            "call @alm_tbl_has %v20 %v15 0",
            "br %v22 %b7 %b8",
            "br %b6",
            "phi %v1 %v14 %b9 0 %b5",
            "call @alm_print_bool %v1",
            "call @alm_print_nl",
            "call @alm_tbl_new %v29 8 0",
            "call @alm_tbl_set %v29 0 1",
            "call @alm_tbl_has %v34 %v29 0",
            "br %v36 %b10 %b11",
            "call @alm_tbl_get %v23 %v15 0 8",
            "br %b9",
            "br %b9",
            "phi %v14 %v24 %b7 0 %b8",
            "call @alm_tbl_free %v15",
            "br %b6",
            "call @alm_tbl_get %v37 %v29 0 8",
            "br %b12",
            "br %b12",
            "phi %v28 %v38 %b10 0 %b11",
            "call @alm_tbl_free %v29",
            "br %v28 %b13 %b14",
            "br %b15",
            "call @alm_tbl_new %v41 8 0",
            "call @alm_tbl_set %v41 0 2",
            "call @alm_tbl_has %v46 %v41 0",
            "br %v48 %b16 %b17",
            "phi %v27 1 %b13 %v40 %b18",
            "call @alm_print_bool %v27",
            "call @alm_print_nl",
            "ret null",
            "call @alm_tbl_get %v49 %v41 0 8",
            "br %b18",
            "br %b18",
            "phi %v40 %v50 %b16 0 %b17",
            "call @alm_tbl_free %v41",
            "br %b15",
        ],
        "t7_cond_temps.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_has %v7 %v2 0",
            "br %v9 %b1 %b2",
            "call @alm_tbl_get %v10 %v2 0 8",
            "br %b3",
            "br %b3",
            "phi %v1 %v11 %b1 0 %b2",
            "call @alm_tbl_free %v2",
            "br %v1 %b4 %b5",
            "call @alm_print_int 9",
            "call @alm_print_nl",
            "br %b6",
            "br %b6",
            "br %b7",
            "phi %v15 0 %b6 %v28 %b8",
            "call @alm_tbl_new %v17 8 0",
            "call @alm_tbl_set %v17 0 5",
            "call @alm_tbl_has %v22 %v17 %v15",
            "br %v24 %b10 %b11",
            "br %b7",
            "ret null",
            "call @alm_tbl_get %v25 %v17 %v15 8",
            "br %b12",
            "br %b12",
            "phi %v16 %v26 %b10 0 %b11",
            "call @alm_tbl_free %v17",
            "br %v16 %b8 %b9",
        ],
        "t8_fn_bodies_replan_recursively.lua" => &["br %b0", "ret null"],
        "t9_deepfree_pruning.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v3 8 0",
            "call @alm_tbl_set %v3 0 1",
            "call @alm_tbl_new %v2 8 138",
            "call @alm_tbl_set_row %v2 0 %v3",
            "call @alm_tbl_new %v8 8 0",
            "call @alm_tbl_set %v8 0 2",
            "call @alm_tbl_new %v7 8 138",
            "call @alm_tbl_set_row %v7 0 %v8",
            "call @alm_print_bool %v1",
            "call @alm_print_nl",
            "call @alm_tbl_free %v7",
            "call @alm_tbl_free %v2",
            "ret null",
        ],
        "l1_control_arm_temp_under_record_ctor.lua" => &[
            "br %b0",
            "br %v3 %b1 %b2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 1",
            "call @alm_tbl_has %v12 %v7 0",
            "br %v14 %b4 %b5",
            "br %b3",
            "phi %v2 %v6 %b6 0 %b2",
            "call @alm_tbl_new %v1 1 4",
            "call @alm_tbl_set_skey %v1 -5808549176572512143 %v2",
            "call @alm_tbl_get_skey %v21 %v1 -5808549176572512143 1",
            "call @alm_print_bool %v21",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "ret null",
            "call @alm_tbl_get %v15 %v7 0 8",
            "br %b6",
            "br %b6",
            "phi %v6 %v16 %b4 0 %b5",
            "call @alm_tbl_free %v7",
            "br %b3",
        ],
        "s1_do_plain_free.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v1 8 0",
            "call @alm_tbl_set %v1 0 1",
            "call @alm_tbl_has %v8 %v1 0",
            "br %v10 %b1 %b2",
            "call @alm_tbl_get %v11 %v1 0 8",
            "call @alm_any_from_int %v12 %v11",
            "br %b3",
            "br %b3",
            "phi %v5 %v12 %b1 %v13 %b2",
            "call @alm_any_print %v5 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "s2_while_body_scope_free.lua" => &[
            "br %b0",
            "br %b1",
            "phi %v2 0 %b0 %v19 %b6",
            "br %v3 %b2 %b3",
            "call @alm_tbl_new %v6 8 0",
            "call @alm_tbl_set %v6 0 %v2",
            "call @alm_tbl_has %v13 %v6 0",
            "br %v15 %b4 %b5",
            "ret null",
            "call @alm_tbl_get %v16 %v6 0 8",
            "call @alm_any_from_int %v17 %v16",
            "br %b6",
            "br %b6",
            "phi %v10 %v17 %b4 %v18 %b5",
            "call @alm_any_print %v10 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v6",
            "br %b1",
        ],
        "s3_if_arm_scope_free.lua" => &[
            "br %b0",
            "br %v1 %b1 %b2",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 1",
            "call @alm_tbl_has %v11 %v4 0",
            "br %v13 %b4 %b5",
            "br %b3",
            "ret null",
            "call @alm_tbl_get %v14 %v4 0 8",
            "call @alm_any_from_int %v15 %v14",
            "br %b6",
            "br %b6",
            "phi %v8 %v15 %b4 %v16 %b5",
            "call @alm_any_print %v8 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v4",
            "br %b3",
        ],
        "s4_root_drain.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v1 8 0",
            "call @alm_tbl_set %v1 0 5",
            "call @alm_tbl_set %v1 1 6",
            "call @alm_tbl_new %v6 8 0",
            "call @alm_tbl_set %v6 0 7",
            "call @alm_tbl_get_trap %v10 %v1 0 8",
            "call @alm_tbl_get_trap %v13 %v6 0 8",
            "call @alm_print_int %v9",
            "call @alm_print_nl",
            "call @alm_tbl_free %v6",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "s5_housed_origin_defers_fire_with_keeps.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_set %v2 1 2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 3",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "call @alm_tbl_new %v12 8 138",
            "call @alm_tbl_get_trap_store %v15 %v1 0 8",
            "call @alm_tbl_set_row %v12 0 %v15",
            "call @alm_tbl_get %v19 %v12 0 8",
            "call @alm_tbl_has %v23 %v19 0",
            "br %v25 %b1 %b2",
            "call @alm_tbl_get %v26 %v19 0 8",
            "call @alm_any_from_int %v27 %v26",
            "br %b3",
            "br %b3",
            "phi %v18 %v27 %b1 %v28 %b2",
            "call @alm_any_print %v18 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v12",
            "call @alm_tbl_free_except %v1 %v15",
            "ret null",
        ],
        "s8_arm_split_do_exit.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 9",
            "call @alm_tbl_set %v2 1 8",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 7",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "br %v13 %b1 %b2",
            "call @alm_tbl_new %v16 8 0",
            "call @alm_tbl_set %v16 0 99",
            "br %b3",
            "call @alm_tbl_get %v20 %v1 0 8",
            "br %b3",
            "phi %v24 1 %b1 0 %b2",
            "phi %v25 %v16 %b1 %v20 %b2",
            "call @alm_tbl_has %v29 %v25 0",
            "br %v31 %b4 %b5",
            "call @alm_tbl_get %v32 %v25 0 8",
            "call @alm_any_from_int %v33 %v32",
            "br %b6",
            "br %b6",
            "phi %v26 %v33 %b4 %v34 %b5",
            "call @alm_any_print %v26 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "br %v36 %b7 %b8",
            "br %b9",
            "call @alm_tbl_free %v25",
            "br %b9",
            "ret null",
        ],
        "s9_arm_split_root.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 9",
            "call @alm_tbl_set %v2 1 8",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 7",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "br %v13 %b1 %b2",
            "call @alm_tbl_new %v16 8 0",
            "call @alm_tbl_set %v16 0 99",
            "br %b3",
            "call @alm_tbl_get %v20 %v1 0 8",
            "br %b3",
            "phi %v24 1 %b1 0 %b2",
            "phi %v25 %v16 %b1 %v20 %b2",
            "call @alm_tbl_has %v29 %v25 0",
            "br %v31 %b4 %b5",
            "call @alm_tbl_get %v32 %v25 0 8",
            "call @alm_any_from_int %v33 %v32",
            "br %b6",
            "br %b6",
            "phi %v26 %v33 %b4 %v34 %b5",
            "call @alm_any_print %v26 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "br %v36 %b7 %b8",
            "br %b9",
            "call @alm_tbl_free %v25",
            "br %b9",
            "ret null",
        ],
        "e2_boundary_return.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v1 8 0",
            "call @alm_tbl_set %v1 0 1",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 2",
            "call @alm_tbl_free %v4",
            "br %b1",
            "phi %v9 %v1 %b0 null %b2",
            "ret %v9",
            "call @alm_tbl_free %v4",
            "call @alm_tbl_free %v1",
            "br %b1",
        ],
        "e4_break_path.lua" => &[
            "br %b0",
            "br %b1",
            "phi %v2 0 %b0 %v12 %b6",
            "br %v3 %b2 %b3",
            "call @alm_tbl_new %v6 8 0",
            "call @alm_tbl_set %v6 0 %v2",
            "br %v9 %b4 %b5",
            "phi %v15 %v2 %b1 %v2 %b4",
            "ret null",
            "call @alm_tbl_free %v6",
            "br %b3",
            "br %b6",
            "call @alm_tbl_free %v6",
            "br %b1",
            "br %b6",
        ],
        "e5_return_keep_temps_ctor_base.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v5 8 0",
            "call @alm_tbl_set %v5 0 1",
            "call @alm_tbl_new %v4 8 138",
            "call @alm_tbl_set_row %v4 0 %v5",
            "call @alm_tbl_get %v3 %v4 0 8",
            "call @alm_tbl_free_except %v4 %v3",
            "br %b1",
            "phi %v11 %v3 %b0 null %b2",
            "call @alm_tbl_has %v15 %v11 0",
            "br %v17 %b3 %b4",
            "br %b1",
            "call @alm_tbl_get %v18 %v11 0 8",
            "call @alm_any_from_int %v19 %v18",
            "br %b5",
            "br %b5",
            "phi %v12 %v19 %b3 %v20 %b4",
            "call @alm_any_print %v12 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v11",
            "ret null",
        ],
        "e6_scalar_return_temps.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 4",
            "call @alm_tbl_get %v3 %v4 0 8",
            "call @alm_tbl_free %v4",
            "br %b1",
            "phi %v9 %v3 %b0 0 %b2",
            "call @alm_print_int %v9",
            "call @alm_print_nl",
            "ret null",
            "br %b1",
        ],
        "e8_fn_scope_exit_localdecl.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 3",
            "call @alm_tbl_has %v10 %v4 0",
            "br %v12 %b1 %b2",
            "call @alm_tbl_get %v13 %v4 0 8",
            "call @alm_any_from_int %v14 %v13",
            "br %b3",
            "br %b3",
            "phi %v7 %v14 %b1 %v15 %b2",
            "call @alm_any_print %v7 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v4",
            "ret null",
        ],
        "e9_fn_scope_exit_assignment.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 3",
            "call @alm_tbl_has %v10 %v4 0",
            "br %v12 %b1 %b2",
            "call @alm_tbl_get %v13 %v4 0 8",
            "call @alm_any_from_int %v14 %v13",
            "br %b3",
            "br %b3",
            "phi %v7 %v14 %b1 %v15 %b2",
            "call @alm_any_print %v7 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v4",
            "ret null",
        ],
        "k1_keep_store_and_root_release.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_set %v2 1 2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 3",
            "call @alm_tbl_set %v7 1 4",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "call @alm_tbl_get %v14 %v1 0 8",
            "call @alm_tbl_new %v19 8 0",
            "call @alm_tbl_set %v19 0 0",
            "call @alm_tbl_set %v19 1 7",
            "call @alm_tbl_set_row_keep %v1 0 %v19 %v14 1",
            "call @alm_tbl_has %v27 %v14 0",
            "br %v29 %b1 %b2",
            "call @alm_tbl_get %v30 %v14 0 8",
            "call @alm_any_from_int %v31 %v30",
            "br %b3",
            "br %b3",
            "phi %v24 %v31 %b1 %v32 %b2",
            "call @alm_tbl_get %v34 %v1 0 8",
            "call @alm_tbl_has %v38 %v34 1",
            "br %v40 %b4 %b5",
            "call @alm_tbl_get %v41 %v34 1 8",
            "call @alm_any_from_int %v42 %v41",
            "br %b6",
            "br %b6",
            "phi %v33 %v42 %b4 %v43 %b5",
            "call @alm_any_print %v24 0",
            "call @alm_print_sep",
            "call @alm_any_print %v33 0",
            "call @alm_print_nl",
            "call @alm_tbl_free_detached %v14",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "k2_no_borrower_no_keep.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_set %v2 1 2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 3",
            "call @alm_tbl_set %v7 1 4",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "call @alm_tbl_new %v16 8 0",
            "call @alm_tbl_set %v16 0 0",
            "call @alm_tbl_set %v16 1 7",
            "call @alm_tbl_set_row %v1 0 %v16",
            "call @alm_tbl_get %v22 %v1 0 8",
            "call @alm_tbl_has %v26 %v22 0",
            "br %v28 %b1 %b2",
            "call @alm_tbl_get %v29 %v22 0 8",
            "call @alm_any_from_int %v30 %v29",
            "br %b3",
            "br %b3",
            "phi %v21 %v30 %b1 %v31 %b2",
            "call @alm_tbl_get %v33 %v1 0 8",
            "call @alm_tbl_has %v37 %v33 1",
            "br %v39 %b4 %b5",
            "call @alm_tbl_get %v40 %v33 1 8",
            "call @alm_any_from_int %v41 %v40",
            "br %b6",
            "br %b6",
            "phi %v32 %v41 %b4 %v42 %b5",
            "call @alm_any_print %v21 0",
            "call @alm_print_sep",
            "call @alm_any_print %v32 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "k3_releases_at_scope_drop_and_rebind.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_set %v2 1 2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 3",
            "call @alm_tbl_set %v7 1 4",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "call @alm_tbl_get %v14 %v1 0 8",
            "call @alm_tbl_new %v19 8 0",
            "call @alm_tbl_set %v19 0 0",
            "call @alm_tbl_set %v19 1 7",
            "call @alm_tbl_set_row_keep %v1 0 %v19 %v14 1",
            "call @alm_tbl_free_detached %v14",
            "call @alm_tbl_get %v24 %v1 1 8",
            "call @alm_tbl_new %v29 8 0",
            "call @alm_tbl_set %v29 0 8",
            "call @alm_tbl_set %v29 1 9",
            "call @alm_tbl_set_row_keep %v1 1 %v29 %v24 1",
            "call @alm_tbl_free_detached %v24",
            "call @alm_tbl_get %v35 %v1 0 8",
            "call @alm_tbl_new %v40 8 0",
            "call @alm_tbl_set %v40 0 5",
            "call @alm_tbl_set %v40 1 6",
            "call @alm_tbl_set_row_keep %v1 0 %v40 %v35 1",
            "call @alm_tbl_get %v45 %v1 1 8",
            "call @alm_tbl_free_detached %v35",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "k4_dynamic_key_names_the_borrower.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_set %v2 1 2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 3",
            "call @alm_tbl_set %v7 1 4",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "call @alm_tbl_reserve %v1 2",
            "br %b1",
            "phi %v16 0 %b0 %v28 %b2",
            "call @alm_tbl_reserve %v1 2",
            "br %v17 %b2 %b3",
            "call @alm_tbl_get %v18 %v1 %v16 8",
            "call @alm_tbl_new %v23 8 0",
            "call @alm_tbl_set %v23 0 %v16",
            "call @alm_tbl_set %v23 1 7",
            "call @alm_tbl_reserve %v23 2",
            "call @alm_tbl_set_row_keep %v1 %v16 %v23 %v18 1",
            "call @alm_tbl_free_detached %v18",
            "br %b1",
            "call @alm_tbl_get %v32 %v1 0 8",
            "call @alm_tbl_has %v36 %v32 1",
            "br %v38 %b4 %b5",
            "call @alm_tbl_get %v39 %v32 1 8",
            "call @alm_any_from_int %v40 %v39",
            "br %b6",
            "br %b6",
            "phi %v31 %v40 %b4 %v41 %b5",
            "call @alm_tbl_get %v43 %v1 1 8",
            "call @alm_tbl_has %v47 %v43 1",
            "br %v49 %b7 %b8",
            "call @alm_tbl_get %v50 %v43 1 8",
            "call @alm_any_from_int %v51 %v50",
            "br %b9",
            "br %b9",
            "phi %v42 %v51 %b7 %v52 %b8",
            "call @alm_any_print %v31 0",
            "call @alm_print_sep",
            "call @alm_any_print %v42 0",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "k5_conditional_borrower_is_named.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_set %v2 1 2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 3",
            "call @alm_tbl_set %v7 1 4",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "call @alm_tbl_new %v15 8 0",
            "call @alm_tbl_set %v15 0 0",
            "call @alm_tbl_get %v14 %v15 0 8",
            "call @alm_tbl_free %v15",
            "br %v20 %b1 %b2",
            "call @alm_tbl_get %v23 %v1 0 8",
            "br %b3",
            "call @alm_tbl_get %v26 %v1 1 8",
            "br %b3",
            "phi %v29 %v23 %b1 %v26 %b2",
            "call @alm_tbl_new %v32 8 0",
            "call @alm_tbl_set %v32 0 0",
            "call @alm_tbl_set %v32 1 7",
            "call @alm_tbl_set_row_keep %v1 0 %v32 %v29 1",
            "call @alm_tbl_new %v39 8 0",
            "call @alm_tbl_set %v39 0 8",
            "call @alm_tbl_set %v39 1 9",
            "call @alm_tbl_set_row_keep %v1 1 %v39 %v29 1",
            "call @alm_tbl_has %v47 %v29 0",
            "br %v49 %b4 %b5",
            "call @alm_tbl_get %v50 %v29 0 8",
            "call @alm_any_from_int %v51 %v50",
            "br %b6",
            "br %b6",
            "phi %v44 %v51 %b4 %v52 %b5",
            "call @alm_any_print %v44 0",
            "call @alm_print_nl",
            "call @alm_tbl_free_detached %v29",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "k6_dot_read_is_a_row_read.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_set %v2 1 2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 3",
            "call @alm_tbl_set %v7 1 4",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row_skey %v1 -5808549176572512143 %v2",
            "call @alm_tbl_set_row_skey %v1 -5808552475107396776 %v7",
            "call @alm_tbl_get_skey %v14 %v1 -5808549176572512143 8",
            "call @alm_tbl_new %v19 8 0",
            "call @alm_tbl_set %v19 0 0",
            "call @alm_tbl_set %v19 1 7",
            "call @alm_tbl_set_row_keep %v1 -5808549176572512143 %v19 %v14 1",
            "call @alm_tbl_has %v27 %v14 0",
            "br %v29 %b1 %b2",
            "call @alm_tbl_get %v30 %v14 0 8",
            "call @alm_any_from_int %v31 %v30",
            "br %b3",
            "br %b3",
            "phi %v24 %v31 %b1 %v32 %b2",
            "call @alm_tbl_get_skey %v35 %v1 -5808552475107396776 8",
            "call @alm_tbl_has %v39 %v35 0",
            "br %v41 %b4 %b5",
            "call @alm_tbl_get %v42 %v35 0 8",
            "call @alm_any_from_int %v43 %v42",
            "br %b6",
            "br %b6",
            "phi %v33 %v43 %b4 %v44 %b5",
            "call @alm_any_print %v24 0",
            "call @alm_print_sep",
            "call @alm_any_print %v33 0",
            "call @alm_print_nl",
            "call @alm_tbl_free_detached %v14",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "k7_string_keyed_keep_rides_the_same_face.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set_skey %v2 -5808529385363204345 1",
            "call @alm_tbl_new %v5 8 0",
            "call @alm_tbl_set_skey %v5 -5808529385363204345 3",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row_skey %v1 -5808549176572512143 %v2",
            "call @alm_tbl_set_row_skey %v1 -5808552475107396776 %v5",
            "call @alm_tbl_get_skey %v10 %v1 -5808549176572512143 8",
            "call @alm_tbl_new %v15 8 0",
            "call @alm_tbl_set_skey %v15 -5808529385363204345 0",
            "call @alm_tbl_set_row_keep %v1 -5808549176572512143 %v15 %v10 1",
            "call @alm_tbl_has %v21 %v10 -5808529385363204345",
            "br %v23 %b1 %b2",
            "call @alm_tbl_get_skey %v24 %v10 -5808529385363204345 8",
            "call @alm_any_from_int %v25 %v24",
            "br %b3",
            "br %b3",
            "phi %v18 %v25 %b1 %v26 %b2",
            "call @alm_tbl_get_skey %v28 %v1 -5808549176572512143 8",
            "call @alm_tbl_has %v32 %v28 -5808529385363204345",
            "br %v34 %b4 %b5",
            "call @alm_tbl_get_skey %v35 %v28 -5808529385363204345 8",
            "call @alm_any_from_int %v36 %v35",
            "br %b6",
            "br %b6",
            "phi %v27 %v36 %b4 %v37 %b5",
            "call @alm_tbl_get_skey %v39 %v1 -5808552475107396776 8",
            "call @alm_tbl_has %v43 %v39 -5808529385363204345",
            "br %v45 %b7 %b8",
            "call @alm_tbl_get_skey %v46 %v39 -5808529385363204345 8",
            "call @alm_any_from_int %v47 %v46",
            "br %b9",
            "br %b9",
            "phi %v38 %v47 %b7 %v48 %b8",
            "call @alm_any_print %v18 0",
            "call @alm_print_sep",
            "call @alm_any_print %v27 0",
            "call @alm_print_sep",
            "call @alm_any_print %v38 0",
            "call @alm_print_nl",
            "call @alm_tbl_free_detached %v10",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "k8_dot_borrower_drains_once.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_set %v2 1 2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 3",
            "call @alm_tbl_set %v7 1 4",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row_skey %v1 -5808549176572512143 %v2",
            "call @alm_tbl_set_row_skey %v1 -5808552475107396776 %v7",
            "call @alm_tbl_get_skey %v14 %v1 -5808549176572512143 8",
            "call @alm_tbl_new %v19 8 0",
            "call @alm_tbl_set %v19 0 5",
            "call @alm_tbl_set %v19 1 6",
            "call @alm_tbl_set_row_skey %v1 -5808552475107396776 %v19",
            "call @alm_tbl_has %v27 %v14 0",
            "br %v29 %b1 %b2",
            "call @alm_tbl_get %v30 %v14 0 8",
            "call @alm_any_from_int %v31 %v30",
            "br %b3",
            "br %b3",
            "phi %v24 %v31 %b1 %v32 %b2",
            "call @alm_tbl_get_skey %v35 %v1 -5808552475107396776 8",
            "call @alm_tbl_has %v39 %v35 0",
            "br %v41 %b4 %b5",
            "call @alm_tbl_get %v42 %v35 0 8",
            "call @alm_any_from_int %v43 %v42",
            "br %b6",
            "br %b6",
            "phi %v33 %v43 %b4 %v44 %b5",
            "call @alm_any_print %v24 0",
            "call @alm_print_sep",
            "call @alm_any_print %v33 0",
            "call @alm_print_nl",
            "call @alm_tbl_free_detached %v14",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "k9_descendant_borrower_is_named.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v3 8 0",
            "call @alm_tbl_set %v3 0 1",
            "call @alm_tbl_set %v3 1 2",
            "call @alm_tbl_new %v2 8 138",
            "call @alm_tbl_set_row %v2 0 %v3",
            "call @alm_tbl_new %v10 8 0",
            "call @alm_tbl_set %v10 0 3",
            "call @alm_tbl_set %v10 1 4",
            "call @alm_tbl_new %v9 8 138",
            "call @alm_tbl_set_row %v9 0 %v10",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v9",
            "call @alm_tbl_get %v19 %v1 0 8",
            "call @alm_tbl_get %v18 %v19 0 8",
            "call @alm_tbl_new %v26 8 0",
            "call @alm_tbl_set %v26 0 9",
            "call @alm_tbl_set %v26 1 8",
            "call @alm_tbl_new %v25 8 138",
            "call @alm_tbl_set_row %v25 0 %v26",
            "call @alm_tbl_set_row_keep %v1 0 %v25 %v18 1",
            "call @alm_tbl_has %v35 %v18 0",
            "br %v37 %b1 %b2",
            "call @alm_tbl_get %v38 %v18 0 8",
            "call @alm_any_from_int %v39 %v38",
            "br %b3",
            "br %b3",
            "phi %v32 %v39 %b1 %v40 %b2",
            "call @alm_tbl_get %v43 %v1 0 8",
            "call @alm_tbl_get %v42 %v43 0 8",
            "call @alm_tbl_has %v48 %v42 1",
            "br %v50 %b4 %b5",
            "call @alm_tbl_get %v51 %v42 1 8",
            "call @alm_any_from_int %v52 %v51",
            "br %b6",
            "br %b6",
            "phi %v41 %v52 %b4 %v53 %b5",
            "call @alm_any_print %v32 0",
            "call @alm_print_sep",
            "call @alm_any_print %v41 0",
            "call @alm_print_nl",
            "call @alm_tbl_free_detached %v18",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "k10_a_descendant_behind_a_held_ghost_is_not_named.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v3 8 0",
            "call @alm_tbl_set %v3 0 1",
            "call @alm_tbl_new %v2 8 138",
            "call @alm_tbl_set_row %v2 0 %v3",
            "call @alm_tbl_new %v8 8 0",
            "call @alm_tbl_set %v8 0 3",
            "call @alm_tbl_new %v7 8 138",
            "call @alm_tbl_set_row %v7 0 %v8",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "call @alm_tbl_get %v14 %v1 0 8",
            "call @alm_tbl_get %v17 %v14 0 8",
            "call @alm_tbl_new %v23 8 0",
            "call @alm_tbl_set %v23 0 9",
            "call @alm_tbl_new %v22 8 138",
            "call @alm_tbl_set_row %v22 0 %v23",
            "call @alm_tbl_set_row_keep %v1 0 %v22 %v14 %v17 2",
            "call @alm_tbl_has %v30 %v17 0",
            "br %v32 %b1 %b2",
            "call @alm_tbl_get %v33 %v17 0 8",
            "call @alm_any_from_int %v34 %v33",
            "br %b3",
            "br %b3",
            "phi %v27 %v34 %b1 %v35 %b2",
            "call @alm_tbl_get %v37 %v14 0 8",
            "call @alm_tbl_has %v41 %v37 0",
            "br %v43 %b4 %b5",
            "call @alm_tbl_get %v44 %v37 0 8",
            "call @alm_any_from_int %v45 %v44",
            "br %b6",
            "br %b6",
            "phi %v36 %v45 %b4 %v46 %b5",
            "call @alm_any_print %v27 0",
            "call @alm_print_sep",
            "call @alm_any_print %v36 0",
            "call @alm_print_nl",
            "call @alm_tbl_free_detached_keep %v14 %v17 1",
            "call @alm_tbl_free_detached %v17",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        other => panic!("no frozen IR skeleton for {other}"),
    };
    skeleton_of(lines)
}

// ————————————————————————————————————————————————————————————————————————
// K1–K10: the displacement keep. A row-valued store that displaces a
// row a live binding borrows spares the row (the keep store) and the
// borrower's death releases it (the detached free). K6 and K8 are the
// dot-syntax reads: `a.n` is `a["n"]`, a row read like the bracket's.
// K9 and K10 are the rows inside a displaced row: a borrower of one is
// named through the lend it reads — unless a live binding surely holds
// the ghost it reads through, whose own keep holds the row whole. Facts are read
// through the dump; the lowering through the skeleton, where the three
// new faces are the law: `alm_tbl_set_row_keep <table> <key> <value>
// <keep…> <count>`, `alm_tbl_free_detached <carrier>`, and
// `alm_tbl_free_detached_keep <carrier> <keep…> <count>` — the drain
// release whose descendant keeps mark the spared rows detached before
// their own releases fire.
// ————————————————————————————————————————————————————————————————————————

/// The keep stores of a skeleton: each `(table, key, value, keeps)`
/// from its one `alm_tbl_set_row_keep` line.
fn keep_stores(skeleton: &common::Skeleton) -> Vec<(String, String, String, Vec<String>)> {
    skeleton
        .lines
        .iter()
        .filter(|line| line.starts_with("call @alm_tbl_set_row_keep "))
        .map(|line| {
            let words: Vec<&str> = line.split_whitespace().collect();
            // The face's last operand is the keep count; the keeps are
            // the operands between the value and it.
            let count: usize = words[words.len() - 1].parse().expect("the keep count");
            let keeps = words[5..words.len() - 1]
                .iter()
                .map(|w| w.to_string())
                .collect::<Vec<_>>();
            assert_eq!(keeps.len(), count, "the count names its keeps: {line}");
            (
                words[2].to_string(),
                words[3].to_string(),
                words[4].to_string(),
                keeps,
            )
        })
        .collect()
}

/// The first skeleton line that is exactly `call @<sym> <operand>`.
fn line_of(skeleton: &common::Skeleton, sym: &str, operand: &str) -> usize {
    let want = format!("call @{sym} {operand}");
    skeleton
        .lines
        .iter()
        .position(|line| *line == want)
        .unwrap_or_else(|| panic!("no {want:?} in:\n{}", skeleton.lines.join("\n")))
}

/// Every derived keep verdict of one instance, flattened across its
/// stores in the transport's deterministic order (O3b's
/// `OwnFacts::displace_keeps` — the retired legacy `ShapeFacts` family
/// was the walk's flow-blind preview of exactly these verdicts).
fn own_keeps(
    own: &alm::shape::own_facts::OwnFacts,
    inst: alm::shape::InstanceId,
) -> Vec<&alm::shape::own_facts::KeepVerdict> {
    own.displace_keeps
        .get(&inst)
        .map(|m| m.values().flatten().collect())
        .unwrap_or_default()
}

const K1: &str = "local a = { {1, 2}, {3, 4} }\n\
                  local r = a[0]\n\
                  a[0] = {0, 7}\n\
                  print(r[0], a[0][1])\n";

#[test]
fn k1_keep_store_and_root_release() {
    let (_, facts, own) = common::own_facts_of(K1);
    // The derivation names the borrower at the store (the exact
    // BindingKey verdict), and the borrower's ghost joins the detached
    // set: the root drain carries the housing's plain free and the
    // borrower's release.
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    assert_eq!(keeps.len(), 1, "the one row-valued store");
    assert_eq!(
        keeps[0].key.name.as_ref(),
        "r",
        "the borrower the store may displace"
    );
    let releases: Vec<_> = facts
        .root_exit_frees
        .iter()
        .filter(|f| f.detached)
        .collect();
    assert_eq!(
        releases
            .iter()
            .map(|f| f.carrier.as_str())
            .collect::<Vec<_>>(),
        ["r"],
        "the borrower releases at the root drain; the housing frees plainly"
    );
    assert!(
        facts
            .root_exit_frees
            .iter()
            .any(|f| f.carrier == "a" && !f.detached),
        "the housing's own free stays plain: {:?}",
        facts
            .root_exit_frees
            .iter()
            .map(|f| (f.carrier.as_str(), f.detached))
            .collect::<Vec<_>>()
    );

    let program =
        lowered("k1_keep_store_and_root_release.lua".into(), K1.into(), true).expect("K1 lowers");
    let skeleton = ir_skeleton(&program);
    let stores = keep_stores(&skeleton);
    assert_eq!(
        stores.len(),
        1,
        "one keep store:\n{}",
        skeleton.lines.join("\n")
    );
    let (table, key, _value, keeps) = &stores[0];
    assert_eq!(key, "0", "the displaced cell's key");
    assert_eq!(keeps.len(), 1, "one borrower");
    // The release is the row's own free and lands before the housing's:
    // the housing's walk frees its lanes, the kept row is none of them.
    let release = line_of(&skeleton, "alm_tbl_free_detached", &keeps[0]);
    let housing = line_of(&skeleton, "alm_tbl_free", table);
    assert!(
        release < housing,
        "the release ({release}) precedes the housing's free ({housing})"
    );
    assert_eq!(
        skeleton.symbols.get("alm_tbl_set_row"),
        Some(&2),
        "the ctor's two rows ride the plain face; the displacing store keeps"
    );
    assert_eq!(
        skeleton.symbols.get("alm_tbl_set_row_keep"),
        Some(&1),
        "a displacing store with a borrower rides the keep face"
    );
    assert_ir_skeleton("k1_keep_store_and_root_release.lua", K1);
}

const K2: &str = "local a = { {1, 2}, {3, 4} }\n\
                  a[0] = {0, 7}\n\
                  print(a[0][0], a[0][1])\n";

#[test]
fn k2_no_borrower_no_keep() {
    // The control: a displacement nobody borrows is the store it
    // always was — the plain row face reclaims, nothing is released,
    // and the dump prints neither family.
    let (_, facts, own) = common::own_facts_of(K2);
    assert!(own_keeps(&own, alm::shape::InstanceId::ROOT).is_empty());
    assert!(facts.release_sites.is_empty());
    assert!(facts.rebind_releases.is_empty());
    assert!(
        facts.root_exit_frees.iter().all(|f| !f.detached),
        "no release without a kept row"
    );
    let program = lowered("k2_no_borrower_no_keep.lua".into(), K2.into(), true).expect("K2 lowers");
    let skeleton = ir_skeleton(&program);
    assert_eq!(
        skeleton.symbols.get("alm_tbl_set_row"),
        Some(&3),
        "the ctor's two rows and the borrower-less displacement, all plain"
    );
    assert!(!skeleton.symbols.contains_key("alm_tbl_set_row_keep"));
    assert!(!skeleton.symbols.contains_key("alm_tbl_free_detached"));
    assert_ir_skeleton("k2_no_borrower_no_keep.lua", K2);
}

const K3: &str = "local a = { {1, 2}, {3, 4} }\n\
                  do\n\
                  \x20   local s = a[0]\n\
                  \x20   a[0] = {0, 7}\n\
                  end\n\
                  local r = a[1]\n\
                  a[1] = {8, 9}\n\
                  r = nil\n\
                  local t = a[0]\n\
                  a[0] = {5, 6}\n\
                  t = a[1]\n";

#[test]
fn k3_releases_at_scope_drop_and_rebind() {
    // Three deaths of a borrower, three releases: the do block's exit
    // (a detached do-exit entry), the nil-drop (a release site), and
    // the rebind (a rebind release naming the binding). Every
    // displacement names its borrower; the last rebind leaves `t` a
    // housed row, whose own root free stays plain.
    let (_, facts, own) = common::own_facts_of(K3);
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    assert_eq!(keeps.len(), 3, "one keep per displacing store");
    for (i, name) in ["s", "r", "t"].iter().enumerate() {
        assert_eq!(
            keeps[i].key.name.as_ref(),
            *name,
            "the displacing stores keep their borrowers in store order"
        );
    }
    assert_eq!(facts.release_sites.len(), 1, "the nil-drop");
    assert_eq!(
        facts.rebind_releases.values().flatten().collect::<Vec<_>>(),
        ["t"],
        "the rebind that leaves a detached row"
    );
    let detached_do_exit: Vec<_> = facts
        .do_exit_frees
        .values()
        .flatten()
        .filter(|f| f.detached)
        .collect();
    assert_eq!(
        detached_do_exit
            .iter()
            .map(|f| f.carrier.as_str())
            .collect::<Vec<_>>(),
        ["s"],
        "the scope's exit releases its borrower"
    );

    let program = lowered(
        "k3_releases_at_scope_drop_and_rebind.lua".into(),
        K3.into(),
        true,
    )
    .expect("K3 lowers");
    let skeleton = ir_skeleton(&program);
    assert_eq!(
        skeleton.symbols.get("alm_tbl_free_detached"),
        Some(&3),
        "a scope exit, a drop, a rebind:\n{}",
        skeleton.lines.join("\n")
    );
    assert_eq!(keep_stores(&skeleton).len(), 3);
    assert_ir_skeleton("k3_releases_at_scope_drop_and_rebind.lua", K3);
}

const K4: &str = "local a = { {1, 2}, {3, 4} }\n\
                  local i = 0\n\
                  while i < 2 do\n\
                  \x20   local r = a[i]\n\
                  \x20   a[i] = {i, 7}\n\
                  \x20   i = i + 1\n\
                  end\n\
                  print(a[0][1], a[1][1])\n";

#[test]
fn k4_dynamic_key_names_the_borrower() {
    // A dynamic key admits every row the base's may-aliasing slots
    // hold as the store's doomed set: the derivation cannot know which
    // cell `a[i]` displaces, and the runtime's compare decides per
    // trip. The loop body's scope releases the borrower each trip.
    let (_, facts, own) = common::own_facts_of(K4);
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    assert_eq!(keeps.len(), 1, "the one store in the body");
    assert_eq!(keeps[0].key.name.as_ref(), "r");
    assert!(
        facts
            .do_exit_frees
            .values()
            .flatten()
            .any(|f| f.detached && f.carrier == "r"),
        "the body's exit releases the borrower"
    );
    let program = lowered(
        "k4_dynamic_key_names_the_borrower.lua".into(),
        K4.into(),
        true,
    )
    .expect("K4 lowers");
    let skeleton = ir_skeleton(&program);
    let stores = keep_stores(&skeleton);
    assert_eq!(stores.len(), 1, "the dynamic-key store is one keep store");
    assert_ne!(stores[0].1, "0", "the key rides a register, not a constant");
    assert_ir_skeleton("k4_dynamic_key_names_the_borrower.lua", K4);
}

const K5: &str = "local a = { {1, 2}, {3, 4} }\n\
                  local mode = ({0})[0]\n\
                  local r\n\
                  if mode == 1 then\n\
                  \x20   r = a[0]\n\
                  else\n\
                  \x20   r = a[1]\n\
                  end\n\
                  a[0] = {0, 7}\n\
                  a[1] = {8, 9}\n\
                  print(r[0])\n";

#[test]
fn k5_conditional_borrower_is_named() {
    // An arm-bound borrower may hold either row; both displacements
    // name it, and its release is conditional by construction — the
    // runtime's own no-op on the row the store never marked.
    let (_, facts, own) = common::own_facts_of(K5);
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    assert_eq!(keeps.len(), 2, "both stores displace a row r may hold");
    for keep in &keeps {
        assert_eq!(
            keep.key.name.as_ref(),
            "r",
            "the arm-bound borrower is every store's keep"
        );
    }
    assert!(
        facts
            .root_exit_frees
            .iter()
            .any(|f| f.detached && f.carrier == "r"),
        "the root drain releases it"
    );
    let program = lowered(
        "k5_conditional_borrower_is_named.lua".into(),
        K5.into(),
        true,
    )
    .expect("K5 lowers");
    assert_eq!(keep_stores(&ir_skeleton(&program)).len(), 2);
    assert_ir_skeleton("k5_conditional_borrower_is_named.lua", K5);
}

const K6: &str = "local a = { n = {1, 2}, m = {3, 4} }\n\
                  local r = a.n\n\
                  a.n = {0, 7}\n\
                  print(r[0], a.m[0])\n";

#[test]
fn k6_dot_read_is_a_row_read() {
    // `a.n` is `a["n"]` — Lua's own law. A table-valued dot read mints
    // the row ghost the bracket spelling mints, so the displacement
    // keep covers it exactly as K7's: the store names the borrower,
    // the root drain releases it. Before, the read's binding aliased
    // the record's own site — the walk took the borrower for a second
    // owner of the row (a plain free of a housed row at every exit)
    // and `decide` rewrote the read's type to the record's on every
    // pass (the fixpoint never converged once a store followed).
    let (ast, facts, own) = common::own_facts_of(K6);
    assert!(facts.diagnostics.is_empty(), "{:?}", facts.diagnostics);
    assert_eq!(ast.len(), 4, "the whole program walked");
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    assert_eq!(keeps.len(), 1, "the one row-valued store");
    assert_eq!(
        keeps[0].key.name.as_ref(),
        "r",
        "the dot read names the borrower the store may displace"
    );
    let releases: Vec<_> = facts
        .root_exit_frees
        .iter()
        .filter(|f| f.detached)
        .collect();
    assert_eq!(
        releases
            .iter()
            .map(|f| f.carrier.as_str())
            .collect::<Vec<_>>(),
        ["r"],
        "the borrower releases at the root drain"
    );
    assert!(
        facts
            .root_exit_frees
            .iter()
            .all(|f| f.carrier != "r" || f.detached),
        "a borrower is no second owner: no plain free in its name: {:?}",
        facts
            .root_exit_frees
            .iter()
            .map(|f| (f.carrier.as_str(), f.detached))
            .collect::<Vec<_>>()
    );

    let program =
        lowered("k6_dot_read_is_a_row_read.lua".into(), K6.into(), true).expect("K6 lowers");
    let skeleton = ir_skeleton(&program);
    let stores = keep_stores(&skeleton);
    assert_eq!(
        stores.len(),
        1,
        "the dot store is one keep store:\n{}",
        skeleton.lines.join("\n")
    );
    assert_eq!(
        skeleton.symbols.get("alm_tbl_set_row_skey"),
        Some(&2),
        "the ctor's two field rows are the only plain string-keyed stores"
    );
    assert_eq!(
        skeleton.symbols.get("alm_tbl_free"),
        Some(&1),
        "one free at the drain — the housing's; the row it lends is released, \
         not freed twice:\n{}",
        skeleton.lines.join("\n")
    );
    assert_ir_skeleton("k6_dot_read_is_a_row_read.lua", K6);
}

const K7: &str = "local a = { [\"n\"] = { [\"x\"] = 1 }, [\"m\"] = { [\"x\"] = 3 } }\n\
                  local r = a[\"n\"]\n\
                  a[\"n\"] = { [\"x\"] = 0 }\n\
                  print(r[\"x\"], a[\"n\"][\"x\"], a[\"m\"][\"x\"])\n";

#[test]
fn k7_string_keyed_keep_rides_the_same_face() {
    // The bracket spelling of a field read mints a ghost (a dynamic
    // key), so the displacement keep covers it: one face, both key
    // lanes, the runtime splitting on the key's tag.
    let (_, _facts, own) = common::own_facts_of(K7);
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    assert_eq!(keeps.len(), 1);
    assert_eq!(keeps[0].key.name.as_ref(), "r");
    let program = lowered(
        "k7_string_keyed_keep_rides_the_same_face.lua".into(),
        K7.into(),
        true,
    )
    .expect("K7 lowers");
    let skeleton = ir_skeleton(&program);
    let stores = keep_stores(&skeleton);
    assert_eq!(stores.len(), 1);
    assert_ne!(stores[0].1, "0", "the string key rides its lane");
    assert_eq!(
        skeleton.symbols.get("alm_tbl_set_row_skey"),
        Some(&2),
        "the ctor's two rows are the only plain string-keyed stores"
    );
    assert_ir_skeleton("k7_string_keyed_keep_rides_the_same_face.lua", K7);
}

const K8: &str = "local a = { n = {1, 2}, m = {3, 4} }\n\
                  local r = a.n\n\
                  a.m = {5, 6}\n\
                  print(r[0], a.m[0])\n";

#[test]
fn k8_dot_borrower_drains_once() {
    // The dot read with no displacement of its own row: `r = a.n`
    // borrows, so the drain is the housing's one free and the
    // borrower's release — never a second free of the row it reads.
    // Before the dot read minted its ghost, the binding aliased the
    // record's site and the drain freed the same row twice (the
    // DOUBLE FREE of `local r = a.n; print(r[0])` at exit), and the
    // sibling store never let the fixpoint converge.
    let (ast, facts, own) = common::own_facts_of(K8);
    assert!(facts.diagnostics.is_empty(), "{:?}", facts.diagnostics);
    assert_eq!(ast.len(), 4, "the whole program walked");
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    // O3b's precision: the sibling slot's displacement never names
    // the sibling's borrower — the legacy's flow-blind ghost match
    // kept r here, the derivation's doomed set (a.m's occupant) does
    // not contain r's row, and the keep the runtime's compare would
    // reject is simply not planned.
    assert!(
        keeps.is_empty(),
        "the sibling store's displacement names no borrower"
    );
    assert!(
        facts
            .root_exit_frees
            .iter()
            .all(|f| f.carrier != "r" || f.detached),
        "a borrower is no second owner: no plain free in its name: {:?}",
        facts
            .root_exit_frees
            .iter()
            .map(|f| (f.carrier.as_str(), f.detached))
            .collect::<Vec<_>>()
    );

    let program =
        lowered("k8_dot_borrower_drains_once.lua".into(), K8.into(), true).expect("K8 lowers");
    let skeleton = ir_skeleton(&program);
    assert_eq!(
        keep_stores(&skeleton).len(),
        0,
        "the sibling store's displacement plans no keep"
    );
    let frees: Vec<_> = skeleton
        .lines
        .iter()
        .filter(|l| l.starts_with("call @alm_tbl_free "))
        .collect();
    assert_eq!(
        frees.len(),
        1,
        "the housing frees once; the borrowed row is released, never freed \
         in the housing's walk and again in the borrower's:\n{}",
        skeleton.lines.join("\n")
    );
    assert_ir_skeleton("k8_dot_borrower_drains_once.lua", K8);
}

const K9: &str = "local a = { { {1, 2} }, { {3, 4} } }\n\
                  local inner = a[0][0]\n\
                  a[0] = { {9, 8} }\n\
                  print(inner[0], a[0][0][1])\n";

#[test]
fn k9_descendant_borrower_is_named() {
    // A row borrowed through a borrow. `inner` reads a cell of the row
    // `a[0]` lent, and the store `a[0] = {…}` displaces that row — its
    // deep free reclaims the rows inside it too. The walk follows the
    // lend (a ghost whose base is a ghost) and names `inner`; the
    // runtime's deep free spares the borrowed descendant and marks it;
    // the borrower's death releases it, like any kept row's.
    let (_, facts, own) = common::own_facts_of(K9);
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    assert_eq!(keeps.len(), 1, "the one row-valued store");
    assert_eq!(
        keeps[0].key.name.as_ref(),
        "inner",
        "the descendant is the store's one borrower"
    );
    let releases: Vec<_> = facts
        .root_exit_frees
        .iter()
        .filter(|f| f.detached)
        .collect();
    assert_eq!(
        releases
            .iter()
            .map(|f| f.carrier.as_str())
            .collect::<Vec<_>>(),
        ["inner"],
        "the descendant releases at the root drain"
    );
    assert!(
        facts
            .root_exit_frees
            .iter()
            .all(|f| f.carrier != "inner" || f.detached),
        "no plain free in the borrower's name: {:?}",
        facts
            .root_exit_frees
            .iter()
            .map(|f| (f.carrier.as_str(), f.detached))
            .collect::<Vec<_>>()
    );

    let program = lowered(
        "k9_descendant_borrower_is_named.lua".into(),
        K9.into(),
        true,
    )
    .expect("K9 lowers");
    let skeleton = ir_skeleton(&program);
    let stores = keep_stores(&skeleton);
    assert_eq!(
        stores.len(),
        1,
        "one keep store:\n{}",
        skeleton.lines.join("\n")
    );
    assert_eq!(stores[0].3.len(), 1, "one keep register — the descendant's");
    assert_eq!(
        skeleton.symbols.get("alm_tbl_free"),
        Some(&1),
        "the housing frees once; the kept descendant is released:\n{}",
        skeleton.lines.join("\n")
    );
    assert_ir_skeleton("k9_descendant_borrower_is_named.lua", K9);
}

const K10: &str = "local a = { { {1} }, { {3} } }\n\
                   local outer = a[0]\n\
                   local s = outer[0]\n\
                   a[0] = { {9} }\n\
                   print(s[0], outer[0][0])\n";

const K10_UNHELD: &str = "local a = { { {1} }, { {3} } }\n\
                          local outer = a[0]\n\
                          local s = outer[0]\n\
                          outer = nil\n\
                          a[0] = { {9} }\n\
                          print(s[0])\n";

#[test]
fn k10_a_descendant_behind_a_held_ghost_is_not_named() {
    // The held base. `outer` surely holds the ghost `s` reads through,
    // so the store keeps the row whole in `outer`'s name and `s`'s row
    // stays housed inside it: `s` is no second borrower, and the
    // store's keeps name `outer` alone. The drain names both carriers:
    // `outer`'s release carries `s`'s row as its descendant keep — the
    // marking that lets `s`'s own release fire the detached gate
    // instead of reaching a row `outer`'s release had freed first (the
    // measured "release of an already released row"; Card 8b, S9.4).
    let (_, facts, own) = common::own_facts_of(K10);
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    // O3b's measured superset: the derivation keeps the base's own
    // borrower AND the descendant directly (the legacy's single outer
    // keep spared s's row through the drain release's descendant keep;
    // the direct keep detaches s's row at the store and s's own death
    // free releases it — the same exactly-once outcome, one verdict
    // per borrower).
    assert_eq!(keeps.len(), 2, "the base and the descendant are both kept");
    assert_eq!(
        keeps[0].key.name.as_ref(),
        "outer",
        "the base's borrower first"
    );
    assert_eq!(keeps[1].key.name.as_ref(), "s", "the descendant second");
    let releases: Vec<_> = facts
        .root_exit_frees
        .iter()
        .filter(|f| f.detached)
        .collect();
    assert_eq!(
        releases
            .iter()
            .map(|f| f.carrier.as_str())
            .collect::<Vec<_>>(),
        ["outer", "s"],
        "the drain releases the base and the descendant, kept first"
    );
    assert_eq!(
        releases[0].keeps,
        vec![alm::shape::Keep::Name("s".into())],
        "the base's release carries the descendant keep that spares its row"
    );

    // The base let go first: nobody holds the ghost `s` reads through,
    // so the descendant is the store's borrower in its own right.
    let (_, facts, own) = common::own_facts_of(K10_UNHELD);
    let keeps = own_keeps(&own, alm::shape::InstanceId::ROOT);
    assert_eq!(keeps.len(), 1, "the one row-valued store");
    assert_eq!(
        keeps[0].key.name.as_ref(),
        "s",
        "an unheld base's descendant is named"
    );
    assert_eq!(
        facts.release_sites.len(),
        0,
        "the base lets go before the store: nothing is detached yet, so its \
         nil-drop is no release site"
    );
    assert!(
        facts
            .root_exit_frees
            .iter()
            .any(|f| f.detached && f.carrier == "s"),
        "the descendant releases at the root drain"
    );

    let program = lowered(
        "k10_a_descendant_behind_a_held_ghost_is_not_named.lua".into(),
        K10.into(),
        true,
    )
    .expect("K10 lowers");
    let skeleton = ir_skeleton(&program);
    let stores = keep_stores(&skeleton);
    assert_eq!(stores.len(), 1);
    assert_eq!(
        stores[0].3.len(),
        2,
        "two keep registers — the base borrower's and the descendant's          (O3b's measured superset):\n{}",
        skeleton.lines.join("\n")
    );
    assert_ir_skeleton("k10_a_descendant_behind_a_held_ghost_is_not_named.lua", K10);
}

// THROWAWAY — the Card 23 sync's oracle re-derivation dump. Deleted
// right after the pins are re-frozen.
#[test]
fn throwaway_dump_measured_skeletons() {
    let pins: &[(&str, &str)] = &[
        ("t1_stmt_temp_index_base.lua", T1),
        ("t2_ctor_escapes_into_binding.lua", T2),
        ("t3_index_base_scans_as_dies.lua", T3),
        ("t4_len_and_binary_operands.lua", T4),
        ("t5_call_arg_fates.lua", T5),
        ("t6_and_or_arm_law.lua", T6),
        ("t7_cond_temps.lua", T7),
        ("t8_fn_bodies_replan_recursively.lua", T8),
        ("t9_deepfree_pruning.lua", T9),
        ("s1_do_plain_free.lua", S1),
        ("s2_while_body_scope_free.lua", S2),
        ("s3_if_arm_scope_free.lua", S3),
        ("s4_root_drain.lua", S4),
        ("s5_housed_origin_defers_fire_with_keeps.lua", S5),
        ("s8_arm_split_do_exit.lua", S8),
        ("s9_arm_split_root.lua", S9),
        ("e2_boundary_return.lua", E2),
        ("e4_break_path.lua", E4),
        ("e5_return_keep_temps_ctor_base.lua", E5),
        ("e6_scalar_return_temps.lua", E6),
        ("e8_fn_scope_exit_localdecl.lua", E8),
        ("e9_fn_scope_exit_assignment.lua", E9),
        ("k1_keep_store_and_root_release.lua", K1),
        ("k2_no_borrower_no_keep.lua", K2),
        ("k3_releases_at_scope_drop_and_rebind.lua", K3),
        ("k4_dynamic_key_names_the_borrower.lua", K4),
        ("k5_conditional_borrower_is_named.lua", K5),
        ("k6_dot_read_is_a_row_read.lua", K6),
        ("k7_string_keyed_keep_rides_the_same_face.lua", K7),
        ("k8_dot_borrower_drains_once.lua", K8),
        ("k9_descendant_borrower_is_named.lua", K9),
        ("k10_a_descendant_behind_a_held_ghost_is_not_named.lua", K10),
    ];
    for (name, text) in pins {
        let program = match lowered(name.to_string(), text.to_string(), true) {
            Ok(p) => p,
            Err((stage, msg)) => {
                println!("=== {name}: REFUSED at {stage:?}: {msg}");
                continue;
            }
        };
        let sk = common::ir_skeleton(&program);
        println!(
            "=== {name} calls={} brs={} rets={} phis={}",
            sk.calls, sk.brs, sk.rets, sk.phis
        );
        for l in &sk.lines {
            println!("  {l}");
        }
    }
}
