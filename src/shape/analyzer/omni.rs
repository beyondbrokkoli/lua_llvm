use crate::ast::NodeId;
use crate::shape::core::{BOUNDARY_ROOT, DECL_PENDING, MOVED_ROOT, NULL_ROOT};
use crate::shape::ty::Ty;
use std::cell::RefCell;
use std::collections::BTreeMap;

use super::{Binding, Prov, Scope};

pub(super) fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("ALM_OMNI").is_some())
}

fn dump_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| match std::env::var("ALM_OMNI") {
        Ok(v) => matches!(v.as_str(), "dump" | "all" | "1"),
        Err(_) => false,
    })
}

fn strict() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("ALM_OMNI_STRICT").is_some())
}

pub(super) type RootFaces = BTreeMap<String, Option<NodeId>>;

fn face(ptr: Option<NodeId>) -> String {
    match ptr {
        Some(p) => format!("fn#{}", p.raw()),
        None => "—".to_string(),
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Tier {
    Frames,
    RootHome,
    InlineChain,
    MasterSnap,
}

impl Tier {
    fn label(self) -> &'static str {
        match self {
            Tier::Frames => "rider-frames",
            Tier::RootHome => "root-home",
            Tier::InlineChain => "inline-chain",
            Tier::MasterSnap => "master-snapshot",
        }
    }
}

struct ScopeStake {
    depth: usize,
    root_faces: RootFaces,
    writes: BTreeMap<String, Vec<Option<NodeId>>>,
}

struct CollectionStake {
    fn_ptr: NodeId,
    label: String,
    root_faces: RootFaces,
    excluded_root_fns: Vec<String>,
}

struct Event {
    line: String,
}

struct Omni {
    pass: u32,
    phase: &'static str,
    stmt_line: Option<usize>,
    events: Vec<Event>,
    scopes: Vec<ScopeStake>,
    collections: Vec<CollectionStake>,
    chain_notes: Vec<String>,
    orphan_trips: usize,
    drag_trips: usize,
    chain_trips: usize,
}

impl Omni {
    fn new() -> Self {
        Omni {
            pass: 0,
            phase: "",
            stmt_line: None,
            events: Vec::new(),
            scopes: Vec::new(),
            collections: Vec::new(),
            chain_notes: Vec::new(),
            orphan_trips: 0,
            drag_trips: 0,
            chain_trips: 0,
        }
    }

    fn ctx(&self) -> String {
        let line = self.stmt_line.map(|l| format!("·L{l}")).unwrap_or_default();
        format!("p{}·{}{}", self.pass, self.phase, line)
    }

    fn record(&mut self, line: String) {
        if self.events.len() < 4096 {
            self.events.push(Event { line });
        }
    }
}

thread_local! {
    static OMNI: RefCell<Omni> = RefCell::new(Omni::new());
}

fn with<R>(f: impl FnOnce(&mut Omni) -> R) -> R {
    OMNI.with(|o| f(&mut o.borrow_mut()))
}

pub(super) fn begin_analysis() {
    if !enabled() {
        return;
    }
    with(|o| *o = Omni::new());
}

pub(super) fn begin_pass(pass: u32, phase: &'static str) {
    if !enabled() {
        return;
    }
    with(|o| {
        o.pass = pass;
        o.phase = phase;
        o.stmt_line = None;
        o.scopes.clear();
        o.collections.clear();
    });
}

pub(super) fn note_stmt(line: usize) {
    if !enabled() {
        return;
    }
    with(|o| o.stmt_line = Some(line));
}

pub(super) fn fmt_ty(t: &Ty) -> String {
    match t {
        Ty::Pending => "pend".to_string(),
        Ty::Int => "int".to_string(),
        Ty::Flt => "flt".to_string(),
        Ty::Bool => "bool".to_string(),
        Ty::Str => "str".to_string(),
        Ty::Ffi => "ffi".to_string(),
        Ty::FfiLib => "ffilib".to_string(),
        Ty::Async => "async".to_string(),
        Ty::Any => "any".to_string(),
        Ty::Conflict => "conflict".to_string(),
        Ty::Tbl(e) => format!("tbl({})", fmt_ty(e)),
        Ty::Closure(p) => format!("fn#{}", p.raw()),
        // Card F6b Stage 2a: the divergent join renders its ARITY only —
        // no NodeId ordering rides the serialized census (N1–N4).
        Ty::ClosureSet(nodes) => format!("fn#set{}", nodes.len()),
        Ty::Unknown(id) => format!("u#{id}"),
    }
}

fn fmt_alias(a: &usize) -> String {
    match *a {
        BOUNDARY_ROOT => "boundary".to_string(),
        MOVED_ROOT => "moved".to_string(),
        NULL_ROOT => "null".to_string(),
        DECL_PENDING => "decl-pend".to_string(),
        _ => format!("s{}", a),
    }
}

fn fmt_prov(p: &Option<Prov>) -> String {
    match p {
        Some(Prov::If(n)) => format!("if#{}", n.raw()),
        Some(Prov::Call(n)) => format!("call#{}", n.raw()),
        None => "—".to_string(),
    }
}

fn fmt_binding(name: &str, b: &Binding) -> String {
    let canary = b.shape.aliases.contains(&BOUNDARY_ROOT) || name == "arg";
    let aliases: Vec<String> = b.shape.aliases.iter().take(4).map(fmt_alias).collect();
    let aliases = if b.shape.aliases.len() > 4 {
        format!("{}…+{}", aliases.join(","), b.shape.aliases.len() - 4)
    } else {
        aliases.join(",")
    };
    format!(
        "  {name:<10} ty={:<14} fn={:<8} prov={:<9} node={:<4} roots=[{}]{}",
        fmt_ty(&b.shape.ty),
        face(b.fn_ptr),
        fmt_prov(&b.prov),
        b.scalar_node
            .map(|n| n.to_string())
            .unwrap_or_else(|| "—".to_string()),
        aliases,
        if canary { "  ⌑canary" } else { "" },
    )
}

pub(super) fn root_faces_of(scopes: &[Scope]) -> RootFaces {
    scopes
        .first()
        .map(|root| {
            root.iter()
                .map(|(n, b)| (n.clone(), b.fn_ptr))
                .collect::<RootFaces>()
        })
        .unwrap_or_default()
}

fn render_scopes(label: &str, scopes: &[Scope]) -> Vec<String> {
    let mut out = vec![format!(
        "┌ {} · {} deep · root bindings {}",
        label,
        scopes.len(),
        scopes.first().map(|s| s.len()).unwrap_or(0)
    )];
    for (d, scope) in scopes.iter().enumerate() {
        let tag = if d == 0 { "root" } else { "scope" };
        out.push(format!("│ d{d} {tag} ─ {} binding(s)", scope.len()));
        for (name, b) in scope {
            for line in fmt_binding(name, b).lines() {
                out.push(format!("│ {line}"));
            }
        }
    }
    out.push("└".to_string());
    out
}

pub(super) fn dump_scopes(label: &str, scopes: &[Scope]) {
    if !enabled() || !dump_on() {
        return;
    }
    with(|o| {
        for line in render_scopes(label, scopes) {
            eprintln!("[omni] {}", o.ctx() + " " + &line);
        }
    });
}

pub(super) fn scope_push(depth: usize, root_faces: &RootFaces) {
    if !enabled() {
        return;
    }
    with(|o| {
        o.scopes.push(ScopeStake {
            depth,
            root_faces: root_faces.clone(),
            writes: BTreeMap::new(),
        });
    });
}

pub(super) fn scope_pop(depth: usize, root_faces_now: &RootFaces) {
    if !enabled() {
        return;
    }
    with(|o| {
        if let Some(stake) = o.scopes.pop() {
            debug_assert_eq!(
                stake.depth, depth,
                "omni scope stakes ride the walk's stack"
            );
            for (name, before) in &stake.root_faces {
                let now = root_faces_now.get(name).copied().flatten();
                if now == *before {
                    continue;
                }
                let moved_by_write = stake.writes.contains_key(name);
                if !moved_by_write {
                    o.orphan_trips += 1;
                    o.record(format!(
                        "{} ⚑ORPHAN scope d{depth} buried '{}' fn face {} → {} \
                         with no write in its lifetime",
                        o.ctx(),
                        name,
                        face(*before),
                        face(now),
                    ));
                }
            }
        }
    });
}

pub(super) fn fn_face_write(
    name: &str,
    home_depth: usize,
    writer_depth: usize,
    ptr: Option<NodeId>,
    via: &str,
) {
    if !enabled() {
        return;
    }
    let canary = home_depth == 0;
    with(|o| {
        for stake in &mut o.scopes {
            stake.writes.entry(name.to_string()).or_default().push(ptr);
        }
        let drag = canary && !o.collections.is_empty();
        o.record(format!(
            "{} ✎fn-face '{}' home=d{} writer=d{} → {} ({}){}{}",
            o.ctx(),
            name,
            home_depth,
            writer_depth,
            face(ptr),
            via,
            if canary { "  ⌑root" } else { "" },
            if drag { "  ⇜DRAG-CANDIDATE" } else { "" },
        ));
    });
}

pub(super) fn collection_begin(
    fn_ptr: NodeId,
    chain: &BTreeMap<String, Option<NodeId>>,
    excluded_root_fns: &[String],
    root_faces: &RootFaces,
) {
    if !enabled() {
        return;
    }
    with(|o| {
        let frozen_in: Vec<&String> = excluded_root_fns
            .iter()
            .filter(|n| {
                match (
                    chain.get(*n).copied().flatten(),
                    root_faces.get(*n).copied().flatten(),
                ) {
                    (Some(frozen), Some(root)) => frozen == root,
                    _ => false,
                }
            })
            .collect();
        if !frozen_in.is_empty() {
            o.chain_trips += 1;
            o.record(format!(
                "{} ⚑CHAIN fn#{}/{} froze root fn name(s) {} INTO the chain",
                o.ctx(),
                fn_ptr.raw(),
                chain.len(),
                frozen_in
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(","),
            ));
        }
        o.chain_notes.push(format!(
            "fn#{:<4} {:>3} entry(s) · root-fn exclusions: {}",
            fn_ptr.raw(),
            chain.len(),
            if excluded_root_fns.is_empty() {
                "∅".to_string()
            } else {
                excluded_root_fns.join(",")
            },
        ));
        o.collections.push(CollectionStake {
            fn_ptr,
            label: format!("fn#{} collection", fn_ptr.raw()),
            root_faces: root_faces.clone(),
            excluded_root_fns: excluded_root_fns.to_vec(),
        });
    });
}

pub(super) fn collection_end(fn_ptr: NodeId, root_faces_now: &RootFaces) {
    if !enabled() {
        return;
    }
    with(|o| {
        if let Some(stake) = o.collections.pop() {
            debug_assert_eq!(
                stake.fn_ptr, fn_ptr,
                "omni collection stakes ride the body walk's nesting"
            );
            for (name, before) in &stake.root_faces {
                let now = root_faces_now.get(name).copied().flatten();
                if now != *before {
                    o.drag_trips += 1;
                    o.record(format!(
                        "{} ⇜DRAG collection {} dragged root '{}' fn face {} → {} \
                         — the body's future applied at the definition point{}",
                        o.ctx(),
                        stake.label,
                        name,
                        face(*before),
                        face(now),
                        if stake.excluded_root_fns.contains(name) {
                            " · chain-excluded (the chain stayed clean; the master moved)"
                                .to_string()
                        } else {
                            String::new()
                        },
                    ));
                }
            }
        }
    });
}

pub(super) enum FnHome {
    Frame(usize),
    Root,
    None,
}

pub(super) fn checker_fn_write(name: &str, home: FnHome, ptr: Option<NodeId>, via: &str) {
    if !enabled() {
        return;
    }
    with(|o| {
        o.record(match home {
            FnHome::Frame(d) => format!(
                "{} ✎checker-fn '{}' frame=d{} → {} ({})",
                o.ctx(),
                name,
                d,
                face(ptr),
                via,
            ),
            FnHome::Root => format!(
                "{} ✎checker-fn '{}' home=root → {} ({}) — the rider's \
                 global foundation carries this face",
                o.ctx(),
                name,
                face(ptr),
                via,
            ),
            FnHome::None => format!(
                "{} ✎checker-fn '{}' → {} ({}) — DROPPED: no home \
                 anywhere (the master snapshot may carry this face)",
                o.ctx(),
                name,
                face(ptr),
                via,
            ),
        });
    });
}

pub(super) fn checker_burial(
    name: &str,
    ptr: Option<NodeId>,
    born_here: bool,
    rescue: bool,
    rescuer: &str,
) {
    if !enabled() {
        return;
    }
    with(|o| {
        if ptr.is_some() {
            o.record(format!(
                "{} ⚑checker-burial '{}' carried {} in a dying frame — {}",
                o.ctx(),
                name,
                face(ptr),
                match (born_here, rescue) {
                    (true, true) => {
                        format!(
                            "the face was born in this frame and dies with it; the \
                             outer binding still answers (the {} re-supplies)",
                            rescuer
                        )
                    }
                    (true, false) => {
                        "the face was born in this frame and dies with it — the \
                         scope owns its grave, nothing re-supplies and nothing owes one"
                            .to_string()
                    }
                    (false, true) => {
                        format!("masked: the {} re-supplies the binding", rescuer)
                    }
                    (false, false) => {
                        "UNMASKED: the binding outlived this frame and nothing \
                         re-supplies — the checker-side orphan"
                            .to_string()
                    }
                },
            ));
            if !born_here && !rescue {
                o.orphan_trips += 1;
            }
        }
    });
}

pub(super) fn resolve_fn(
    name: &str,
    tier: Tier,
    answered: Option<Option<NodeId>>,
    frames_digest: &str,
) {
    if !enabled() {
        return;
    }
    with(|o| {
        o.record(format!(
            "{} →resolve '{}' tier={} → {} · frames{}",
            o.ctx(),
            name,
            tier.label(),
            match answered {
                Some(Some(p)) => face(Some(p)),
                Some(None) => "Some(None) — a known value binding".to_string(),
                None => "miss — no tier carries the name".to_string(),
            },
            frames_digest,
        ));
    });
}

pub(super) fn finish() {
    if !enabled() {
        return;
    }
    with(|o| {
        eprintln!("[omni] ══ omni report ══");
        for note in &o.chain_notes {
            eprintln!("[omni] defcollection · {note}");
        }
        eprintln!(
            "[omni] events: {} · trips: orphan-burial {} (hard) · root-drag {} (soft) · chain-freeze {} (hard)",
            o.events.len(),
            o.orphan_trips,
            o.drag_trips,
            o.chain_trips,
        );
        for ev in &o.events {
            eprintln!("[omni]   {}", ev.line);
        }
        if o.orphan_trips > 0 || o.chain_trips > 0 {
            eprintln!(
                "[omni] ⚑ {} hard trip(s) — the scope law the omni layer guards was broken",
                o.orphan_trips + o.chain_trips,
            );
            if strict() {
                panic!("omni: hard invariant tripped under ALM_OMNI_STRICT");
            }
        }
        eprintln!("[omni] ══ end ══");
    });
}
