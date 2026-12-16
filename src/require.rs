use crate::ast::{CtorKey, Expr, Loc, Mint, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::surface::Surface;
use crate::visit::{self, Visitor};
use crate::{lexer, parser};
use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::path::{Path, PathBuf};

struct Expander<'a> {
    surface: Surface,
    module_root: Option<PathBuf>,
    cache: BTreeMap<PathBuf, String>,
    stack: Vec<(PathBuf, String)>,
    counter: usize,
    preamble: Vec<Stmt>,
    diags: Vec<Diagnostic>,
    mint: &'a mut Mint,
}

pub fn expand(
    stmts: Vec<Stmt>,
    surface: &Surface,
    module_root: Option<&Path>,
    mint: &mut Mint,
) -> Result<Vec<Stmt>, Vec<Diagnostic>> {
    let mut ex = Expander {
        surface: *surface,
        module_root: module_root.map(Path::to_path_buf),
        cache: BTreeMap::new(),
        stack: Vec::new(),
        counter: 0,
        preamble: Vec::new(),
        diags: Vec::new(),
        mint,
    };
    let mut body = ex.splice_chunk(stmts);
    if ex.diags.is_empty() {
        let mut whole = std::mem::take(&mut ex.preamble);
        whole.append(&mut body);
        ex.census(&whole);
        if ex.diags.is_empty() {
            return Ok(whole);
        }
    }
    Err(ex.diags)
}

impl<'a> Expander<'a> {
    fn splice_chunk(&mut self, stmts: Vec<Stmt>) -> Vec<Stmt> {
        let mut out = Vec::with_capacity(stmts.len());
        let mut renames: Vec<(String, String)> = Vec::new();
        for mut stmt in stmts {
            match self.take_require_site(&mut stmt) {
                Ok(Some((user, path, loc))) => match self.module(&path, loc) {
                    Ok(cache_name) => {
                        renames.retain(|(from, _)| from != &user);
                        renames.push((user, cache_name));
                    }
                    Err(d) => self.diags.push(d),
                },
                Ok(None) => {
                    if !renames.is_empty() {
                        for (from, to) in &renames {
                            rename_in_stmt(&mut stmt, from, to);
                        }
                        renames.retain(|(from, _)| !stmt_declares(&stmt, from));
                    }
                    out.push(stmt);
                }
                Err(d) => self.diags.push(d),
            }
        }
        out
    }

    fn take_require_site(
        &mut self,
        stmt: &mut Stmt,
    ) -> Result<Option<(String, String, Loc)>, Diagnostic> {
        let Stmt::LocalDecl {
            names, exprs, loc, ..
        } = stmt
        else {
            return Ok(None);
        };
        if !is_require_call(exprs.first()) {
            return Ok(None);
        }
        let (user, path) = {
            let Expr::Call { args, .. } = &exprs[0] else {
                unreachable!("the guard matched a require call");
            };
            let Expr::String { value, .. } = &args[0] else {
                unreachable!("a require call carries one string literal");
            };
            if names.len() != 1 || exprs.len() != 1 {
                return Err(Diagnostic::ty(
                    "require binds one name — 'local M = \
                     require(\"dotted.path\")' is the whole shape",
                )
                .with_site(Some(loc.line as usize)));
            }
            (names[0].clone(), value.clone())
        };
        names.clear();
        exprs.clear();
        Ok(Some((user, path, *loc)))
    }

    fn module(&mut self, path: &str, loc: Loc) -> Result<String, Diagnostic> {
        if path == "bit" {
            return Err(Diagnostic::ty(
                "require(\"bit\") — the bit lane is M5 (checker Int \
                 builtins with the LuaJIT bit semantics); until it \
                 lands the dialect has no bit",
            )
            .with_site(Some(loc.line as usize)));
        }
        let Some(root) = self.module_root.clone() else {
            return Err(Diagnostic::ty(format!(
                "require(\"{path}\") — dotted requires resolve against \
                 --module-root; the flag anchors the module tree and this \
                 compile carries none",
            ))
            .with_site(Some(loc.line as usize)));
        };
        let segs: Vec<&str> = path.split('.').collect();
        if !segs.iter().all(|s| {
            !s.is_empty()
                && s.chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        }) {
            return Err(Diagnostic::ty(format!(
                "require(\"{path}\") — module paths are dotted names \
                 (runtime.services.memory), never filesystem spellings",
            ))
            .with_site(Some(loc.line as usize)));
        }
        let mut file = root;
        for seg in &segs[..segs.len() - 1] {
            file.push(seg);
        }
        file.push(format!("{}.lua", segs[segs.len() - 1]));
        let resolved = std::fs::canonicalize(&file).unwrap_or_else(|_| file.clone());
        if let Some(cache_name) = self.cache.get(&resolved).cloned() {
            return Ok(cache_name);
        }
        if self.stack.iter().any(|(p, _)| p == &resolved) {
            let chain: Vec<String> = self
                .stack
                .iter()
                .map(|(_, s)| s.clone())
                .chain(std::iter::once(path.to_string()))
                .collect();
            return Err(Diagnostic::ty(format!(
                "require cycle: {} — modules inline at their require \
                 sites, so a module chain may not reach back into itself",
                chain.join(" -> ")
            ))
            .with_site(Some(loc.line as usize)));
        }
        let source = std::fs::read_to_string(&file).map_err(|_| {
            Diagnostic::ty(format!(
                "require(\"{path}\") — no module at {} (--module-root \
                 anchors the tree; one file per dotted name)",
                file.display(),
            ))
            .with_site(Some(loc.line as usize))
        })?;
        let chunk = parse_module(&source, &self.surface, &mut *self.mint).map_err(|ds| {
            for d in &ds {
                self.diags
                    .push(Diagnostic::ty(format!("module '{path}': {}", d.text)).with_site(d.site));
            }
            Diagnostic::ty(format!(
                "module '{path}' does not parse — the splice refuses \
                 to inline a chunk the front rejects",
            ))
            .with_site(Some(loc.line as usize))
        })?;
        let Some(Stmt::Return { value: Some(_), .. }) = chunk.last() else {
            return Err(Diagnostic::ty(format!(
                "module '{path}' returns nothing — a module's top-level \
                 'return <table>' is the binding its requirers receive",
            ))
            .with_site(Some(loc.line as usize)));
        };
        self.stack.push((resolved.clone(), path.to_string()));
        for stmt in &chunk {
            if let Stmt::Assignment { name, expr, .. } = stmt
                && matches!(expr, Expr::Function { .. })
            {
                let parts: Vec<&str> = name.split('.').collect();
                if parts.len() == 2 && body_names_table(expr, parts[0]) {
                    self.stack.pop();
                    return Err(Diagnostic::ty(format!(
                        "module '{path}': 'function {}.{}' references \
                         '{}' — a self-referential module function is the \
                         closed-vtable lane's customer, not M3's; spell the \
                         state as captured locals between the functions",
                        parts[0], parts[1], parts[0],
                    ))
                    .with_site(Some(loc.line as usize)));
                }
            }
        }
        let chunk = p26_desugar(chunk, &mut self.counter, &mut *self.mint);
        let body = self.splice_chunk(chunk);
        self.stack.pop();
        let i = self.counter;
        self.counter += 1;
        let fn_name = format!("mod$fn${i}");
        let cache_name = format!("mod$ret${i}");
        self.preamble.push(Stmt::LocalDecl {
            names: vec![fn_name.clone()],
            exprs: vec![Expr::Function {
                params: Vec::new(),
                body,
                id: self.mint.mint(),
            }],
            loc,
            id: self.mint.mint(),
        });
        self.preamble.push(Stmt::LocalDecl {
            names: vec![cache_name.clone()],
            exprs: vec![Expr::Call {
                callee: Box::new(Expr::Identifier {
                    name: fn_name,
                    id: self.mint.mint(),
                }),
                args: Vec::new(),
                id: self.mint.mint(),
            }],
            loc,
            id: self.mint.mint(),
        });
        self.cache.insert(resolved, cache_name.clone());
        Ok(cache_name)
    }

    fn census(&mut self, stmts: &[Stmt]) {
        struct LeftoverRequire {
            line: Option<usize>,
            hits: Vec<usize>,
        }
        impl Visitor for LeftoverRequire {
            type Break = Infallible;
            fn enter_stmt(&mut self, stmt: &Stmt) -> Result<(), Self::Break> {
                self.line = Some(stmt.loc().line as usize);
                Ok(())
            }
            fn visit_call(
                &mut self,
                callee: &Expr,
                _args: &[Expr],
                _id: NodeId,
            ) -> Result<(), Self::Break> {
                if matches!(callee, Expr::Identifier { name, .. } if name == "require")
                    && let Some(line) = self.line
                {
                    self.hits.push(line);
                }
                visit::walk_expr(self, callee)
            }
        }
        let mut v = LeftoverRequire {
            line: None,
            hits: Vec::new(),
        };
        let _ = visit::walk_stmts(&mut v, stmts);
        for line in v.hits {
            self.diags.push(
                Diagnostic::ty(
                    "require is top-level-only and binds a fresh local — \
                     'local M = require(\"dotted.path\")'; a site inside a \
                     function or nested block has no chunk of its own",
                )
                .with_site(Some(line)),
            );
        }
    }
}

fn is_require_call(expr: Option<&Expr>) -> bool {
    matches!(
        expr,
        Some(Expr::Call { callee, args, .. })
            if matches!(callee.as_ref(), Expr::Identifier { name, .. } if name == "require")
                && args.len() == 1
                && matches!(args.first(), Some(Expr::String { .. }))
    )
}

fn ident_ok(s: &str) -> bool {
    !s.is_empty()
        && s.chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn p26_desugar(stmts: Vec<Stmt>, name_counter: &mut usize, mint: &mut Mint) -> Vec<Stmt> {
    let mut sugar: BTreeMap<usize, (String, String)> = BTreeMap::new();
    let mut fn_exprs: BTreeMap<usize, Expr> = BTreeMap::new();
    for (idx, stmt) in stmts.iter().enumerate() {
        if let Stmt::Assignment { name, expr, .. } = stmt
            && matches!(expr, Expr::Function { .. })
        {
            let parts: Vec<&str> = name.split('.').collect();
            if parts.len() == 2
                && parts.iter().all(|p| ident_ok(p))
                && !body_names_table(expr, parts[0])
            {
                sugar.insert(idx, (parts[0].to_string(), parts[1].to_string()));
                fn_exprs.insert(idx, expr.clone());
            }
        }
    }
    let mut ctor_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, stmt) in stmts.iter().enumerate() {
        if let Stmt::LocalDecl { names, exprs, .. } = stmt
            && names.len() == 1
            && matches!(exprs.first(), Some(Expr::TableCtor { .. }))
            && sugar.values().any(|(t, ..)| t == &names[0])
        {
            ctor_idx.entry(names[0].clone()).or_insert(idx);
        }
    }
    // The plan's fourth slot carries the fn expr's id — the origin the
    // ctor-entry identifier will record — captured here, BEFORE the
    // first loop moves the expr into the hoisted LocalDecl (H9's
    // exact-target law rides on the pair).
    let mut hoist_plan: BTreeMap<usize, Vec<(String, String, usize, NodeId)>> = BTreeMap::new();
    for (&idx, (table, field)) in &sugar {
        if let Some(&ci) = ctor_idx.get(table) {
            let name = format!("mod$sugar${}", *name_counter);
            *name_counter += 1;
            let origin = fn_exprs[&idx].id();
            hoist_plan
                .entry(ci)
                .or_default()
                .push((field.clone(), name, idx, origin));
        }
    }
    if hoist_plan.is_empty() {
        return stmts;
    }
    let mut out: Vec<Stmt> = Vec::with_capacity(stmts.len() + 4);
    let mut consumed: BTreeSet<usize> = BTreeSet::new();
    for (idx, mut stmt) in stmts.into_iter().enumerate() {
        if let Some(fields) = hoist_plan.get(&idx) {
            let loc = stmt.loc();
            for (_, hoisted, sugar_idx, _) in fields {
                let expr = fn_exprs.remove(sugar_idx).expect("the sugar map held it");
                consumed.insert(*sugar_idx);
                out.push(Stmt::LocalDecl {
                    names: vec![hoisted.clone()],
                    exprs: vec![expr],
                    loc,
                    id: mint.mint(),
                });
            }
            if let Stmt::LocalDecl { exprs, .. } = &mut stmt
                && let Expr::TableCtor { entries, .. } = &mut exprs[0]
            {
                for (field, hoisted, _, origin) in fields {
                    entries.push((
                        CtorKey::Str(field.clone()),
                        Expr::Identifier {
                            name: hoisted.clone(),
                            id: mint.mint_with_origin(*origin),
                        },
                    ));
                }
            }
            out.push(stmt);
            continue;
        }
        if consumed.contains(&idx) {
            continue;
        }
        out.push(stmt);
    }
    out
}
fn body_names_table(expr: &Expr, table: &str) -> bool {
    struct Find(bool, String);
    impl Visitor for Find {
        type Break = Infallible;
        fn visit_identifier(&mut self, name: &str, _id: NodeId) -> Result<(), Self::Break> {
            if name == self.1 {
                self.0 = true;
            }
            Ok(())
        }
    }
    let mut f = Find(false, table.to_string());
    let _ = visit::walk_expr(&mut f, expr);
    f.0
}

fn stmt_declares(stmt: &Stmt, name: &str) -> bool {
    match stmt {
        Stmt::LocalDecl { names, .. } => names.iter().any(|n| n == name),
        _ => false,
    }
}

fn rename_in_stmts(stmts: &mut [Stmt], from: &str, to: &str) {
    let mut shadowed = false;
    for s in stmts {
        if shadowed {
            return;
        }
        rename_in_stmt(s, from, to);
        if stmt_declares(s, from) {
            shadowed = true;
        }
    }
}

fn rename_in_stmt(stmt: &mut Stmt, from: &str, to: &str) {
    match stmt {
        Stmt::LocalDecl { exprs, .. } => {
            for e in exprs {
                rename_in_expr(e, from, to);
            }
        }
        Stmt::Assignment { expr, .. } => rename_in_expr(expr, from, to),
        Stmt::IndexAssign {
            obj, key, value, ..
        } => {
            rename_in_expr(obj, from, to);
            rename_in_expr(key, from, to);
            rename_in_expr(value, from, to);
        }
        Stmt::While {
            condition, body, ..
        } => {
            rename_in_expr(condition, from, to);
            rename_in_stmts(body, from, to);
        }
        Stmt::Do { body, .. } => rename_in_stmts(body, from, to),
        Stmt::If {
            condition,
            then_body,
            else_body,
            ..
        } => {
            rename_in_expr(condition, from, to);
            rename_in_stmts(then_body, from, to);
            rename_in_stmts(else_body, from, to);
        }
        Stmt::Print { exprs, .. } => {
            for e in exprs {
                rename_in_expr(e, from, to);
            }
        }
        Stmt::Expr { expr, .. } => rename_in_expr(expr, from, to),
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                rename_in_expr(e, from, to);
            }
        }
        Stmt::Break { .. } => {}
    }
}

fn rename_in_expr(expr: &mut Expr, from: &str, to: &str) {
    match expr {
        Expr::Identifier { name, .. } => {
            if name == from {
                *name = to.to_string();
            }
        }
        Expr::Function { params, body, .. } => {
            if !params.iter().any(|p| p == from) {
                rename_in_stmts(body, from, to);
            }
        }
        Expr::TableCtor { entries, .. } => {
            for (k, e) in entries.iter_mut() {
                if let CtorKey::Expr(ke) = k {
                    rename_in_expr(ke, from, to);
                }
                rename_in_expr(e, from, to);
            }
        }
        Expr::Index { obj, key, .. } => {
            rename_in_expr(obj, from, to);
            rename_in_expr(key, from, to);
        }
        Expr::BinaryOp { left, right, .. } => {
            rename_in_expr(left, from, to);
            rename_in_expr(right, from, to);
        }
        Expr::UnaryOp { expr, .. } => rename_in_expr(expr, from, to),
        Expr::Field { obj, .. } => rename_in_expr(obj, from, to),
        Expr::Call { callee, args, .. } => {
            rename_in_expr(callee, from, to);
            for a in args {
                rename_in_expr(a, from, to);
            }
        }
        Expr::Integer { .. }
        | Expr::Float { .. }
        | Expr::Boolean { .. }
        | Expr::String { .. }
        | Expr::Nil { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. }
        | Expr::FfiModule { .. }
        | Expr::AsyncModule { .. } => {}
    }
}

fn parse_module(
    source: &str,
    surface: &Surface,
    mint: &mut Mint,
) -> Result<Vec<Stmt>, Vec<Diagnostic>> {
    let src = crate::source::SourceFile::new("<module>", source);
    let out = lexer::lex(&src);
    let mut diagnostics = Vec::new();
    if let Some(err) = &out.error {
        diagnostics.push(Diagnostic::syntax(err.text.clone()).with_site(Some(err.line)));
    }
    let tokens = out
        .tokens
        .into_iter()
        .map(|(t, span)| (t, span.start))
        .collect();
    let mut parser = parser::Parser::new(tokens, &src, surface, mint);
    let ast = parser.parse_program();
    diagnostics.extend(parser.diagnostics);
    if diagnostics.is_empty() {
        Ok(ast)
    } else {
        Err(diagnostics)
    }
}
