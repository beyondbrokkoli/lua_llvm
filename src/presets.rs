use crate::surface::{DivMode, DynamicMode, Flag, LenMode, NilMode};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Preset {
    Alm,
    Lua54,
    Luajit,
}

impl Preset {
    pub fn parse(name: &str) -> Result<Preset, String> {
        match name {
            "alm" => Ok(Preset::Alm),
            "lua5.4" => Ok(Preset::Lua54),
            "luajit" => Ok(Preset::Luajit),
            _ => Err(format!(
                "alm compiler error: unknown compat preset '{name}' — \
                 the presets are alm, lua5.4, luajit"
            )),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Preset::Alm => "alm",
            Preset::Lua54 => "lua5.4",
            Preset::Luajit => "luajit",
        }
    }

    pub fn flags(self) -> &'static [Flag] {
        match self {
            Preset::Alm => &[
                Flag::IndexBase(0),
                Flag::ForLimitInclusive(false),
                Flag::LenMode(LenMode::Reserve),
                Flag::FloorDiv(false),
                Flag::DivMode(DivMode::Const),
                Flag::NilMode(NilMode::Minimal),
                Flag::DynamicMode(DynamicMode::Any),
            ],
            Preset::Lua54 => &[
                Flag::IndexBase(1),
                Flag::ForLimitInclusive(true),
                Flag::LenMode(LenMode::Run),
                Flag::FloorDiv(false),
                Flag::DivMode(DivMode::Runtime),
                Flag::NilMode(NilMode::Minimal),
                Flag::DynamicMode(DynamicMode::Any),
            ],
            Preset::Luajit => &[
                Flag::IndexBase(1),
                Flag::ForLimitInclusive(true),
                Flag::LenMode(LenMode::Run),
                Flag::FloorDiv(true),
                Flag::DivMode(DivMode::Runtime),
                Flag::NilMode(NilMode::Minimal),
                Flag::DynamicMode(DynamicMode::Any),
            ],
        }
    }
}

pub fn family(flag: &Flag) -> usize {
    match flag {
        Flag::IndexBase(_) => 0,
        Flag::ForLimitInclusive(_) => 1,
        Flag::LenMode(_) => 2,
        Flag::FloorDiv(_) => 3,
        Flag::DivMode(_) => 4,
        Flag::NilMode(_) => 5,
        Flag::DynamicMode(_) => 6,
    }
}

pub fn word(flag: &Flag) -> String {
    match flag {
        Flag::IndexBase(v) => format!("--index-base={v}"),
        Flag::ForLimitInclusive(true) => "--for-limit=inclusive".to_string(),
        Flag::ForLimitInclusive(false) => "--for-limit=exclusive".to_string(),
        Flag::LenMode(LenMode::Reserve) => "--len=reserve".to_string(),
        Flag::LenMode(LenMode::Run) => "--len=run".to_string(),
        Flag::FloorDiv(true) => "--floor-div=refuse".to_string(),
        Flag::FloorDiv(false) => "--floor-div=allow".to_string(),
        Flag::DivMode(DivMode::Const) => "--div=const".to_string(),
        Flag::DivMode(DivMode::Runtime) => "--div=runtime".to_string(),
        Flag::NilMode(NilMode::Zero) => "--nil=zero".to_string(),
        Flag::NilMode(NilMode::Minimal) => "--nil=minimal".to_string(),
        Flag::DynamicMode(DynamicMode::Any) => "--dynamic=any".to_string(),
        Flag::DynamicMode(DynamicMode::Minimal) => "--dynamic=minimal".to_string(),
    }
}

/// the flag families the surface carries; PresetState indexes by them
pub const FAMILY_COUNT: usize = 7;

#[derive(Default)]
pub struct PresetState {
    compat: [Option<Flag>; FAMILY_COUNT],
    compat_name: [Option<&'static str>; FAMILY_COUNT],
    explicit: [Option<Flag>; FAMILY_COUNT],
}

impl PresetState {
    pub fn add_explicit(&mut self, flag: Flag) -> Result<(), String> {
        let k = family(&flag);
        if let Some(pv) = self.compat[k]
            && pv != flag
        {
            return Err(conflict(
                self.compat_name[k].expect("a recorded preset"),
                pv,
                &flag,
            ));
        }
        self.explicit[k] = Some(flag);
        Ok(())
    }

    pub fn add_preset(&mut self, preset: Preset) -> Result<(), String> {
        for flag in preset.flags() {
            let k = family(flag);
            if let Some(ev) = self.explicit[k]
                && ev != *flag
            {
                return Err(conflict(preset.name(), *flag, &ev));
            }
            if let Some(pv) = self.compat[k]
                && pv != *flag
            {
                return Err(format!(
                    "alm compiler error: --compat={} sets {}, which conflicts with \
                     --compat={}'s {}",
                    preset.name(),
                    word(flag),
                    self.compat_name[k].expect("a recorded preset"),
                    word(&pv),
                ));
            }
            self.compat[k] = Some(*flag);
            self.compat_name[k] = Some(preset.name());
        }
        Ok(())
    }
}

fn conflict(preset: &str, preset_flag: Flag, other: &Flag) -> String {
    format!(
        "alm compiler error: --compat={} sets {}, which conflicts with the explicit {}",
        preset,
        word(&preset_flag),
        word(other),
    )
}
