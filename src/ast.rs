#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(u32);

impl NodeId {
    /// The node's raw number — for census and debug messages. Reading
    /// is legal anywhere; construction is `Mint`'s alone, so no module
    /// outside this one can forge a `NodeId` from a bare integer.
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// node identity is this compilation's: ids are 0..n in deterministic
/// parse-and-splice order — the main chunk's parse (including parse-time
/// desugars), then depth-first require resolution (per required module:
/// parse and module desugar, then its nested requires, then its splice
/// glue); comparing ids for program order is forbidden — program order is
/// the CFG's, not the counter's.
///
/// Created once per compilation and threaded through the parser, the
/// desugars and the require splice; minting is `&mut self` and fails
/// loud on overflow. Not `Clone`: one compilation, one counter.
#[derive(Debug, Default)]
pub struct Mint {
    next: u32,
}

impl Mint {
    pub fn new() -> Mint {
        Mint { next: 0 }
    }

    pub fn mint(&mut self) -> NodeId {
        let id = self.next;
        self.next = self.next.checked_add(1).expect("NodeId overflow");
        NodeId(id)
    }
}

#[derive(Debug, Clone)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    IntDiv,
    Mod,
    LessThan,
    GreaterThan,
    LessEq,
    GreaterEq,
    Equal,
    NotEqual,
    And,
    Or,
    Concat,
}

#[derive(Debug, Clone)]
pub enum UnOp {
    Neg,
    Not,
    Len,
}

#[derive(Debug, Clone)]
pub enum CtorKey {
    Const { slot: i64, positional: bool },
    Expr(Expr),
    Str(String),
}

#[derive(Debug, Clone)]
pub enum Expr {
    Integer {
        value: i64,
        id: NodeId,
    },
    Float {
        value: f64,
        id: NodeId,
    },
    Boolean {
        value: bool,
        id: NodeId,
    },
    String {
        value: String,
        id: NodeId,
    },
    Nil {
        id: NodeId,
    },
    TableCtor {
        entries: Vec<(CtorKey, Expr)>,
        line: u32,
        id: NodeId,
    },
    Identifier {
        name: String,
        id: NodeId,
    },
    Index {
        obj: Box<Expr>,
        key: Box<Expr>,
        id: NodeId,
    },
    BinaryOp {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
        id: NodeId,
    },
    UnaryOp {
        op: UnOp,
        expr: Box<Expr>,
        id: NodeId,
    },
    SysAllocCount {
        id: NodeId,
    },
    SysExecCount {
        id: NodeId,
    },
    FfiModule {
        id: NodeId,
    },
    AsyncModule {
        id: NodeId,
    },
    Field {
        obj: Box<Expr>,
        name: String,
        id: NodeId,
    },
    Function {
        params: Vec<String>,
        body: Vec<Stmt>,
        id: NodeId,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
        id: NodeId,
    },
}

impl Expr {
    pub fn id(&self) -> NodeId {
        match self {
            Expr::Integer { id, .. }
            | Expr::Float { id, .. }
            | Expr::Boolean { id, .. }
            | Expr::String { id, .. }
            | Expr::Nil { id }
            | Expr::TableCtor { id, .. }
            | Expr::Identifier { id, .. }
            | Expr::Index { id, .. }
            | Expr::BinaryOp { id, .. }
            | Expr::UnaryOp { id, .. }
            | Expr::SysAllocCount { id }
            | Expr::SysExecCount { id }
            | Expr::FfiModule { id }
            | Expr::AsyncModule { id }
            | Expr::Field { id, .. }
            | Expr::Function { id, .. }
            | Expr::Call { id, .. } => *id,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Loc {
    pub line: u32,
    pub col: u32,
}

#[derive(Debug, Clone)]
pub enum Stmt {
    LocalDecl {
        names: Vec<String>,
        exprs: Vec<Expr>,
        loc: Loc,
        id: NodeId,
    },
    Assignment {
        name: String,
        expr: Expr,
        loc: Loc,
        id: NodeId,
    },
    IndexAssign {
        obj: Expr,
        key: Expr,
        value: Expr,
        loc: Loc,
        id: NodeId,
    },
    While {
        condition: Expr,
        body: Vec<Stmt>,
        loc: Loc,
        id: NodeId,
    },
    Do {
        body: Vec<Stmt>,
        loc: Loc,
        id: NodeId,
    },
    If {
        condition: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        loc: Loc,
        id: NodeId,
    },
    Print {
        exprs: Vec<Expr>,
        loc: Loc,
        id: NodeId,
    },
    Expr {
        expr: Expr,
        loc: Loc,
        id: NodeId,
    },
    Return {
        value: Option<Expr>,
        loc: Loc,
        id: NodeId,
    },
    Break {
        loc: Loc,
        id: NodeId,
    },
}

impl Stmt {
    pub fn loc(&self) -> Loc {
        match self {
            Stmt::LocalDecl { loc, .. }
            | Stmt::Assignment { loc, .. }
            | Stmt::IndexAssign { loc, .. }
            | Stmt::While { loc, .. }
            | Stmt::Do { loc, .. }
            | Stmt::If { loc, .. }
            | Stmt::Print { loc, .. }
            | Stmt::Expr { loc, .. }
            | Stmt::Return { loc, .. }
            | Stmt::Break { loc, .. } => *loc,
        }
    }

    pub fn id(&self) -> NodeId {
        match self {
            Stmt::LocalDecl { id, .. }
            | Stmt::Assignment { id, .. }
            | Stmt::IndexAssign { id, .. }
            | Stmt::While { id, .. }
            | Stmt::Do { id, .. }
            | Stmt::If { id, .. }
            | Stmt::Print { id, .. }
            | Stmt::Expr { id, .. }
            | Stmt::Return { id, .. }
            | Stmt::Break { id, .. } => *id,
        }
    }
}

pub fn has_early_exit(stmts: &[Stmt]) -> bool {
    use crate::visit::{Visitor, walk_expr, walk_stmts};

    struct EarlyExitFinder {
        loop_depth: usize,
    }

    impl Visitor for EarlyExitFinder {
        type Break = ();

        fn visit_return(
            &mut self,
            _value: Option<&Expr>,
            _loc: Loc,
            _id: NodeId,
        ) -> Result<(), Self::Break> {
            Err(())
        }

        fn visit_break(&mut self, _loc: Loc, _id: NodeId) -> Result<(), Self::Break> {
            if self.loop_depth == 0 {
                return Err(());
            }
            Ok(())
        }

        fn visit_while(
            &mut self,
            condition: &Expr,
            body: &[Stmt],
            _loc: Loc,
            _id: NodeId,
        ) -> Result<(), Self::Break> {
            self.loop_depth += 1;
            walk_expr(self, condition)?;
            walk_stmts(self, body)?;
            self.loop_depth -= 1;
            Ok(())
        }

        fn visit_function(
            &mut self,
            _params: &[String],
            _body: &[Stmt],
            _id: NodeId,
        ) -> Result<(), Self::Break> {
            Ok(())
        }
    }

    let mut f = EarlyExitFinder { loop_depth: 0 };
    walk_stmts(&mut f, stmts).is_err()
}
