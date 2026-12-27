use crate::backend::decls::{SymId, Used};
use crate::ir::{DbgBind, RegKind, SourceLoc};
use std::collections::HashMap;
use std::path::Path;

pub(super) fn llvm_bytes(bytes: &[u8]) -> String {
    let mut out = String::new();
    for &b in bytes {
        match b {
            b'"' => out.push_str("\\22"),
            b'\\' => out.push_str("\\5C"),
            0x20..=0x7E => out.push(b as char),
            _ => out.push_str(&format!("\\{b:02X}")),
        }
    }
    out
}

pub(super) const DI_FILE: usize = 3;
pub(super) const DI_CU: usize = 4;
/// The root `@alm_exec` subprogram's node — its metadata stays pinned
/// byte-for-byte; compiled fns mint their own subprograms below it.
pub(super) const DI_SP: usize = 5;
const DI_FN_TY: usize = 6;
const DI_PTR_TY: usize = 7;
const DI_I64_TY: usize = 8;
const DI_F64_TY: usize = 9;
const DI_BOOL_TY: usize = 10;
const DI_ANY_TY: usize = 11;
const DI_FLAGS: usize = 12;
const DI_VAR_BASE: usize = 15;

pub(super) struct DebugMeta {
    defs: String,
    next: usize,
    /// Card F6a (audit fix 1): location nodes keyed PER SUBPROGRAM —
    /// `(sp, line, col)`. A compiled fn whose body hits the same
    /// source line/column as the root (e.g. a bind flush's `(1, 1)`
    /// fallback) must mint its own `!DILocation` scoped to its own
    /// `DISubprogram`, never reuse the root's `!5`-scoped node. The
    /// root's entries key on `DI_SP`, so the minting order (and every
    /// node id the sealed locks name) is unchanged.
    locs: HashMap<(usize, u32, u32), usize>,
    /// Card F6a: local-variable nodes keyed per subprogram scope —
    /// two fns declaring a same-named binding mint distinct nodes.
    /// The root's entries key on `DI_SP`, so the minting order (and
    /// every node id the sealed locks name) is unchanged.
    vars: HashMap<(usize, String), usize>,
}

impl DebugMeta {
    pub(super) fn new(source: &Path) -> Option<Self> {
        let file_name = source.file_name()?.to_string_lossy().into_owned();
        let dir = source
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_string_lossy()
            .into_owned();
        let mut defs = String::new();
        defs.push_str(&format!(
            "!{DI_FILE} = !DIFile(filename: \"{}\", directory: \"{}\")\n",
            llvm_bytes(file_name.as_bytes()),
            llvm_bytes(dir.as_bytes())
        ));
        defs.push_str(&format!(
            "!{DI_CU} = distinct !DICompileUnit(language: DW_LANG_C99, file: !{DI_FILE}, \
             producer: \"alm\", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, \
             enums: !{{}})\n"
        ));
        defs.push_str(&format!(
            "!{DI_SP} = distinct !DISubprogram(name: \"alm_exec\", linkageName: \"alm_exec\", \
             scope: !{DI_FILE}, file: !{DI_FILE}, line: 1, type: !{DI_FN_TY}, scopeLine: 1, \
             spFlags: DISPFlagDefinition, unit: !{DI_CU})\n"
        ));
        defs.push_str(&format!(
            "!{DI_FN_TY} = !DISubroutineType(types: !{{null, !{DI_PTR_TY}, !{DI_PTR_TY}}})\n\
             !{DI_PTR_TY} = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)\n\
             !{DI_I64_TY} = !DIBasicType(name: \"i64\", size: 64, encoding: DW_ATE_signed)\n\
             !{DI_F64_TY} = !DIBasicType(name: \"f64\", size: 64, encoding: DW_ATE_float)\n\
             !{DI_BOOL_TY} = !DIBasicType(name: \"bool\", size: 8, encoding: DW_ATE_boolean)\n\
             !{DI_ANY_TY} = !DIBasicType(name: \"any\", size: 64, encoding: DW_ATE_unsigned)\n"
        ));
        defs.push_str(&format!(
            "!{DI_FLAGS} = !{{i32 2, !\"Dwarf Version\", i32 4}}\n\
             !{} = !{{i32 2, !\"Debug Info Version\", i32 3}}\n\
             !{} = !{{i32 2, !\"PIC Level\", i32 2}}\n",
            DI_FLAGS + 1,
            DI_FLAGS + 2
        ));
        Some(Self {
            defs,
            next: DI_VAR_BASE,
            locs: HashMap::new(),
            vars: HashMap::new(),
        })
    }

    pub(super) fn loc_node(&mut self, loc: SourceLoc) -> usize {
        self.loc_node_in(DI_SP, loc)
    }

    /// Card F6a: a location scoped to the given subprogram — the root
    /// path (`loc_node`) pins `DI_SP` byte-for-byte; compiled fn
    /// bodies scope their locations to their own DISubprogram.
    pub(super) fn loc_node_in(&mut self, sp: usize, loc: SourceLoc) -> usize {
        let key = (sp, loc.line, loc.col);
        if let Some(&id) = self.locs.get(&key) {
            return id;
        }
        let id = self.next;
        self.next += 1;
        self.defs.push_str(&format!(
            "!{id} = distinct !DILocation(line: {}, column: {}, scope: !{sp})\n",
            loc.line, loc.col
        ));
        self.locs.insert(key, id);
        id
    }

    /// Card F6a: a distinct DISubprogram for one compiled fn. The
    /// name/linkage carry the fn's symbol; the type rides the shared
    /// `ptr, ptr` subroutine type (env-first, one return).
    pub(super) fn fn_subprogram(&mut self, symbol: &str) -> usize {
        let id = self.next;
        self.next += 1;
        self.defs.push_str(&format!(
            "!{id} = distinct !DISubprogram(name: \"{symbol}\", linkageName: \"{symbol}\", \
             scope: !{DI_FILE}, file: !{DI_FILE}, line: 1, type: !{DI_FN_TY}, scopeLine: 1, \
             spFlags: DISPFlagDefinition, unit: !{DI_CU})\n",
            symbol = llvm_bytes(symbol.as_bytes())
        ));
        id
    }

    /// Card F6a: a local-variable node scoped to the given subprogram —
    /// the root's binds pass `DI_SP` (the sealed node numbering), a
    /// compiled fn its own DISubprogram.
    fn var_node_in(&mut self, sp: usize, bind: &DbgBind) -> usize {
        let key = (sp, bind.name.clone());
        if let Some(&id) = self.vars.get(&key) {
            return id;
        }
        let id = self.next;
        self.next += 1;
        let ty = match bind.kind {
            RegKind::Int => DI_I64_TY,
            RegKind::Float => DI_F64_TY,
            RegKind::Bool => DI_BOOL_TY,
            RegKind::Any => DI_ANY_TY,
            RegKind::Ptr => DI_PTR_TY,
        };
        let arg = bind
            .param
            .map(|n| format!("arg: {n}, "))
            .unwrap_or_default();
        let line = bind.loc.map(|l| l.line).unwrap_or(0);
        self.defs.push_str(&format!(
            "!{id} = !DILocalVariable(name: \"{}\", {arg}scope: !{sp}, file: !{DI_FILE}, \
             line: {line}, type: !{ty})\n",
            llvm_bytes(bind.name.as_bytes())
        ));
        self.vars.insert(key, id);
        id
    }

    pub(super) fn tail(&self) -> String {
        format!(
            "\n!llvm.dbg.cu = !{{!{DI_CU}}}\n\
             !llvm.module.flags = !{{!{DI_FLAGS}, !{}, !{}}}\n{}",
            DI_FLAGS + 1,
            DI_FLAGS + 2,
            self.defs
        )
    }
}

fn dbg_ty(kind: RegKind) -> &'static str {
    match kind {
        RegKind::Int => "i64",
        RegKind::Float => "double",
        RegKind::Bool => "i1",
        RegKind::Any => "i64",
        RegKind::Ptr => "ptr",
    }
}

pub(super) fn attach_dbg(code: &mut String, start: usize, node: usize) {
    let added = code[start..].to_string();
    code.truncate(start);
    for line in added.split_inclusive('\n') {
        if line.starts_with("  ") && !line.trim().is_empty() {
            code.push_str(line.trim_end_matches('\n'));
            code.push_str(&format!(", !dbg !{node}\n"));
        } else {
            code.push_str(line);
        }
    }
}

pub(super) fn flush_binds(
    code: &mut String,
    decls: &mut Used,
    dbg: &mut Option<DebugMeta>,
    binds: &mut Vec<&DbgBind>,
) {
    flush_binds_in(code, decls, dbg, binds, DI_SP);
}

/// Card F6a: the bind flush scoped to a subprogram — compiled fn
/// bodies scope their variables and locations to their own node.
pub(super) fn flush_binds_in(
    code: &mut String,
    decls: &mut Used,
    dbg: &mut Option<DebugMeta>,
    binds: &mut Vec<&DbgBind>,
    sp: usize,
) {
    for bind in binds.drain(..) {
        let Some(d) = dbg else { continue };
        decls.need(SymId::DbgValue);
        let var = d.var_node_in(sp, bind);
        let loc = bind.loc.unwrap_or(SourceLoc { line: 1, col: 1 });
        let dbg_loc = d.loc_node_in(sp, loc);
        code.push_str(&format!(
            "  call void @llvm.dbg.value(metadata {} %v{}, metadata !{}, \
             metadata !DIExpression()), !dbg !{}\n",
            dbg_ty(bind.kind),
            bind.reg,
            var,
            dbg_loc
        ));
    }
}
