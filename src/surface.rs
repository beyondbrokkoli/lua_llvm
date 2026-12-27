#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Surface {
    pub(crate) index_base: i64,
    pub(crate) for_limit_inclusive: bool,
    pub(crate) len_mode: LenMode,
    pub(crate) floor_div_refused: bool,
    pub(crate) div_mode: DivMode,
    pub(crate) nil_mode: NilMode,
    pub(crate) dynamic_mode: DynamicMode,
    pub(crate) float_render: FloatRender,
    /// Card F6a: the compilation-mode seam — pipeline configuration
    /// riding the surface bag (the driver forwards the surface
    /// wholesale; D5 keeps crates/alm-driver frozen, so a dedicated
    /// Invocation field could never reach the pipeline through the
    /// frozen binary). Auto keeps the sealed inline-expansion law
    /// byte-for-byte; the compiled gate opens with the F6a Stage-2
    /// marking pass. Parsed by `--compile=` in cli.rs — pipeline
    /// configuration, not a surface law.
    pub(crate) compile_mode: CompileMode,
}

impl Surface {
    pub fn index_base(&self) -> i64 {
        self.index_base
    }

    pub fn for_limit_inclusive(&self) -> bool {
        self.for_limit_inclusive
    }

    pub fn len_mode(&self) -> LenMode {
        self.len_mode
    }

    pub fn floor_div_refused(&self) -> bool {
        self.floor_div_refused
    }

    pub fn div_mode(&self) -> DivMode {
        self.div_mode
    }

    pub fn nil_mode(&self) -> NilMode {
        self.nil_mode
    }

    pub fn dynamic_mode(&self) -> DynamicMode {
        self.dynamic_mode
    }

    pub fn float_render(&self) -> FloatRender {
        self.float_render
    }

    pub fn compile_mode(&self) -> CompileMode {
        self.compile_mode
    }
}

/// Card F6a: the compilation mode — `auto` (the default) keeps every
/// sealed monomorphic non-recursive call inline-expanded (all 351
/// locks byte-identical); `compiled` forces compiled emission for
/// user functions (the differential testing lever); `inline` keeps
/// the existing recursion walls.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum CompileMode {
    #[default]
    Auto,
    Inline,
    Compiled,
}

/// Card F6a: the per-compilation policy plan — the surface's mode plus
/// the internal per-`NodeId` overrides. This is the decision boundary
/// the card keeps internal: no source annotation or pragma ever rides
/// a program; a library caller (or a Stage-2 test) names fns here.
/// Lives beside `CompileMode` so the shape side can consume it without
/// reaching into the pipeline.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CompilePlan {
    pub mode: CompileMode,
    pub overrides: std::collections::BTreeMap<crate::ast::NodeId, CompileMode>,
}

impl CompilePlan {
    /// The plan a CLI compile carries — the surface's mode, no
    /// overrides (the overrides seam exists for library/test callers).
    pub fn of_surface(surface: &Surface) -> Self {
        Self {
            mode: surface.compile_mode(),
            overrides: std::collections::BTreeMap::new(),
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum LenMode {
    #[default]
    Reserve,
    Run,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum DivMode {
    #[default]
    Const,
    Runtime,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum NilMode {
    #[default]
    Minimal,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum DynamicMode {
    #[default]
    Any,
    Minimal,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum FloatRender {
    #[default]
    Default,
    Lua54,
    Luajit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flag {
    IndexBase(i64),
    ForLimitInclusive(bool),
    LenMode(LenMode),
    FloorDiv(bool),
    DivMode(DivMode),
    NilMode(NilMode),
    DynamicMode(DynamicMode),
}

impl Flag {
    pub fn parse(word: &str) -> Result<Flag, String> {
        if let Some(raw) = word.strip_prefix("--index-base=") {
            match raw.parse::<i64>() {
                Ok(0) => Ok(Flag::IndexBase(0)),
                Ok(1) => Ok(Flag::IndexBase(1)),
                _ => Err(format!(
                    "alm compiler error: --index-base must be 0 or 1, got '{raw}' \
                     (the machinery is base-parametric; the surface is a toggle)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--for-limit=") {
            match raw {
                "exclusive" => Ok(Flag::ForLimitInclusive(false)),
                "inclusive" => Ok(Flag::ForLimitInclusive(true)),
                _ => Err(format!(
                    "alm compiler error: --for-limit must be 'exclusive' or 'inclusive', \
                     got '{raw}' (inclusive latches limit + 1 and keeps the guard; \
                     the value is a declared surface, not a number)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--len=") {
            match raw {
                "reserve" => Ok(Flag::LenMode(LenMode::Reserve)),
                "run" => Ok(Flag::LenMode(LenMode::Run)),
                _ => Err(format!(
                    "alm compiler error: --len must be 'reserve' or 'run', got '{raw}' \
                     (the value is a declared surface, not a number)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--floor-div=") {
            match raw {
                "refuse" => Ok(Flag::FloorDiv(true)),
                "allow" => Ok(Flag::FloorDiv(false)),
                _ => Err(format!(
                    "alm compiler error: --floor-div must be 'allow' or 'refuse', got '{raw}' \
                     (the value is a declared surface, not a number)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--div=") {
            match raw {
                "const" => Ok(Flag::DivMode(DivMode::Const)),
                "runtime" => Ok(Flag::DivMode(DivMode::Runtime)),
                _ => Err(format!(
                    "alm compiler error: --div must be 'const' or 'runtime', got '{raw}' \
                     (compile-time constant divisors vs runtime zero guards)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--nil=") {
            match raw {
                // the dummy branch: the zero-total surface is retired
                // (Card 62) — the arm stays so a future profile grows
                // into the axis instead of re-plumbing it
                "zero" => Err("alm compiler error: --nil=zero is retired (Card 62) — the \
                     zero-total surface is deprecated, not maintained; absent \
                     reads render nil on every surface (--nil=minimal)"
                    .to_string()),
                "minimal" => Ok(Flag::NilMode(NilMode::Minimal)),
                _ => Err(format!(
                    "alm compiler error: --nil must be 'minimal', got '{raw}' \
                     (minimal is the standing default — nil for reads the compiler \
                     proves absent; the zero value retired — Card 62)"
                )),
            }
        } else if let Some(raw) = word.strip_prefix("--dynamic=") {
            match raw {
                "any" => Ok(Flag::DynamicMode(DynamicMode::Any)),
                "minimal" => Ok(Flag::DynamicMode(DynamicMode::Minimal)),
                _ => Err(format!(
                    "alm compiler error: --dynamic must be 'any' or 'minimal', got '{raw}' \
                     (any is the standing dynamic surface; minimal refuses every implicit \
                      widening to Any at the adopt-flip)"
                )),
            }
        } else {
            Err(format!(
                "alm compiler error: Unknown flag '{word}'. Flags must come before the source file."
            ))
        }
    }

    pub fn apply(self, surface: &mut Surface) {
        match self {
            Flag::IndexBase(base) => surface.index_base = base,
            Flag::ForLimitInclusive(inclusive) => surface.for_limit_inclusive = inclusive,
            Flag::LenMode(mode) => surface.len_mode = mode,
            Flag::FloorDiv(refuse) => surface.floor_div_refused = refuse,
            Flag::DivMode(mode) => surface.div_mode = mode,
            Flag::NilMode(mode) => surface.nil_mode = mode,
            Flag::DynamicMode(mode) => surface.dynamic_mode = mode,
        }
    }
}
