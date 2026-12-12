#![allow(unsafe_op_in_unsafe_fn)]
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicUsize};
use std::sync::{Once, OnceLock};

pub use alm_abi::*;

pub mod any;
pub mod async_rt;
pub mod exec;
pub mod ffi;
pub mod print_guard;
pub mod str;
pub mod table;
pub mod vm;

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableMode {
    Dense = 0,
    Sparse = 1,
}

#[repr(C)]
pub struct AlmTable {
    pub data: *mut u8,
    pub len: i64,
    pub reserve: usize,
    pub esize: usize,
    pub mode: TableMode,
    pub contains_tables: u8,
    pub elem_kind: u8,
    pub len_policy: LenPolicy,
    pub detached: u8,
    pub sparse_map: *mut HashMap<i64, u64>,
    pub border: i64,
    pub cap: i64,
}

#[repr(C)]
pub(crate) struct TableSide {
    pub map: HashMap<i64, u64>,
    pub park: Vec<u64>,
}

const _: () = {
    use std::mem::offset_of;
    assert!(
        offset_of!(TableSide, map) == 0,
        "TableSide.map must sit at offset 0 — the header's side pointer is the map's address"
    );
};

impl TableSide {
    pub(crate) fn with_map(map: HashMap<i64, u64>) -> Self {
        TableSide {
            map,
            park: Vec::new(),
        }
    }
}

const _: () = {
    use std::mem::{offset_of, size_of};
    assert!(
        size_of::<AlmTable>() == alm_abi::ALM_TABLE_SIZE,
        "AlmTable must stay the 64-byte ABI"
    );

    macro_rules! assert_abi_offsets {
        ($( $field:ident == $off:expr ),* $(,)?) => {
            $(
                assert!(offset_of!(AlmTable, $field) == $off);
            )*
        };
    }

    assert_abi_offsets! {
        data == alm_abi::ALM_TABLE_DATA_OFFSET,
        len == alm_abi::ALM_TABLE_LEN_OFFSET,
        reserve == alm_abi::ALM_TABLE_RESERVE_OFFSET,
        esize == alm_abi::ALM_TABLE_ESIZE_OFFSET,
        mode == alm_abi::ALM_TABLE_MODE_OFFSET,
        contains_tables == alm_abi::ALM_TABLE_CONTAINS_TABLES_OFFSET,
        elem_kind == alm_abi::ALM_TABLE_ELEM_KIND_OFFSET,
        len_policy == alm_abi::ALM_TABLE_LEN_POLICY_OFFSET,
        detached == alm_abi::ALM_TABLE_DETACHED_OFFSET,
        sparse_map == alm_abi::ALM_TABLE_SPARSE_MAP_OFFSET,
        border == alm_abi::ALM_TABLE_BORDER_OFFSET,
        cap == alm_abi::ALM_TABLE_CAP_OFFSET,
    }
};

impl AlmTable {
    pub fn sparse_entries(&self) -> Option<&HashMap<i64, u64>> {
        debug_assert!(matches!(self.mode, TableMode::Sparse));
        unsafe { self.sparse_map.as_ref() }
    }

    pub fn sparse_entries_mut(&mut self) -> &mut HashMap<i64, u64> {
        debug_assert!(matches!(self.mode, TableMode::Sparse));
        unsafe {
            self.sparse_map
                .as_mut()
                .expect("a Sparse table owns its record map")
        }
    }

    pub fn dense_overflow(&self) -> Option<&HashMap<i64, u64>> {
        debug_assert!(matches!(self.mode, TableMode::Dense));
        unsafe { self.sparse_map.as_ref() }
    }

    pub fn dense_overflow_mut(&mut self) -> &mut HashMap<i64, u64> {
        debug_assert!(matches!(self.mode, TableMode::Dense));
        self.lazy_map()
    }

    pub fn string_keys(&self) -> Option<&HashMap<i64, u64>> {
        unsafe { self.sparse_map.as_ref() }
    }

    pub fn string_keys_mut(&mut self) -> &mut HashMap<i64, u64> {
        self.lazy_map()
    }

    fn lazy_map(&mut self) -> &mut HashMap<i64, u64> {
        if self.sparse_map.is_null() {
            let side = Box::new(TableSide::with_map(HashMap::with_capacity(1)));
            self.sparse_map = Box::into_raw(side).cast::<HashMap<i64, u64>>();
        }
        unsafe { self.sparse_map.as_mut().expect("the map was just minted") }
    }

    pub(crate) fn side(&self) -> Option<&TableSide> {
        unsafe { self.sparse_map.cast::<TableSide>().as_ref() }
    }

    pub(crate) fn side_mut(&mut self) -> &mut TableSide {
        self.lazy_map();
        unsafe {
            self.sparse_map
                .cast::<TableSide>()
                .as_mut()
                .expect("the side was just minted")
        }
    }
}

pub(crate) static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);
pub(crate) static TOTAL_COUNT: AtomicUsize = AtomicUsize::new(0);

pub(crate) const EXEC_UNREGISTERED: i32 = -2;
pub(crate) static EXEC_ID: OnceLock<i32> = OnceLock::new();
pub(crate) static IS_EXE: AtomicBool = AtomicBool::new(false);
pub(crate) static LOCAL_LEAK_HOOK: Once = Once::new();

#[cold]
#[inline(never)]
pub(crate) fn fatal_abort(msg: std::fmt::Arguments<'_>) -> ! {
    eprintln!("{msg}");
    std::process::abort();
}

macro_rules! alm_fatal {
    ($($arg:tt)*) => {
        fatal_abort(format_args!($($arg)*))
    };
}
pub(crate) use alm_fatal;

macro_rules! alm_dbgln {
    ($($arg:tt)*) => {
        if dbg_enabled() {
            eprintln!($($arg)*);
        }
    };
}
pub(crate) use alm_dbgln;

fn dbg_enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("ALM_DBG").is_some())
}

pub use any::*;
pub use async_rt::*;
pub use exec::*;
pub use ffi::*;
pub use print_guard::*;
pub use str::*;
pub use table::*;
pub use vm::*;
