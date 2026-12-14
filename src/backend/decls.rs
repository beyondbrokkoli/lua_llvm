macro_rules! runtime_symbols {
    ( $( $id:ident => $name:literal => $decl:literal ),* $(,)? ) => {
                #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum SymId {
            $( $id, )*
        }

        impl SymId {
                        pub const ALL: &'static [SymId] = &[ $( SymId::$id, )* ];

                        pub const fn name(self) -> &'static str {
                match self {
                    $( SymId::$id => $name, )*
                }
            }
        }

                pub const RT_ABI: &[(SymId, &str)] = &[ $( (SymId::$id, $decl), )* ];
    };
}

runtime_symbols! {
    Floor => "llvm.floor.f64" => "declare double @llvm.floor.f64(double)",
    TblNew => "alm_tbl_new" => "declare ptr @alm_tbl_new(i64, i8)",
    TblReserve => "alm_tbl_reserve" => "declare void @alm_tbl_reserve(ptr, i64)",
    TblReserveWidened => "alm_tbl_reserve_widened" => "declare void @alm_tbl_reserve_widened(ptr, i64, i64)",
    TblFree => "alm_tbl_free" => "declare void @alm_tbl_free(ptr)",
    TblFreeExcept => "alm_tbl_free_except" => "declare void @alm_tbl_free_except(ptr, ptr)",
    TblFreeExceptN => "alm_tbl_free_except_n" => "declare void @alm_tbl_free_except_n(ptr, ptr, i64)",
    TblFreeDetached => "alm_tbl_free_detached" => "declare void @alm_tbl_free_detached(ptr)",
    TblFreeDetachedKeep => "alm_tbl_free_detached_keep" => "declare void @alm_tbl_free_detached_keep(ptr, ptr, i64)",
    TblGet => "alm_tbl_get" => "declare void @alm_tbl_get(ptr, i64, ptr, i64)",
    TblGetTrap => "alm_tbl_get_trap" => "declare void @alm_tbl_get_trap(ptr, i64, ptr, i64)",
    TblGetTrapStore => "alm_tbl_get_trap_store" => "declare void @alm_tbl_get_trap_store(ptr, i64, ptr, i64)",
    TblGetTrapSkey => "alm_tbl_get_trap_skey" => "declare void @alm_tbl_get_trap_skey(ptr, i64, ptr, i64)",
    TblGetTrapStoreSkey => "alm_tbl_get_trap_store_skey" => "declare void @alm_tbl_get_trap_store_skey(ptr, i64, ptr, i64)",
    TblSet => "alm_tbl_set" => "declare void @alm_tbl_set(ptr, i64, ptr)",
    TblSetRow => "alm_tbl_set_row" => "declare void @alm_tbl_set_row(ptr, i64, ptr)",
    TblGetAny => "alm_tbl_get_any" => "declare i64 @alm_tbl_get_any(ptr, i64)",
    TblSetAny => "alm_tbl_set_any" => "declare void @alm_tbl_set_any(ptr, i64, i64)",
    TblGetSkey => "alm_tbl_get_skey" => "declare void @alm_tbl_get_skey(ptr, i64, ptr, i64)",
    TblSetSkey => "alm_tbl_set_skey" => "declare void @alm_tbl_set_skey(ptr, i64, ptr)",
    TblSetRowSkey => "alm_tbl_set_row_skey" => "declare void @alm_tbl_set_row_skey(ptr, i64, ptr)",
    TblSetRowKeep => "alm_tbl_set_row_keep" => "declare void @alm_tbl_set_row_keep(ptr, i64, ptr, ptr, i64)",
    TblGetAnySkey => "alm_tbl_get_any_skey" => "declare i64 @alm_tbl_get_any_skey(ptr, i64)",
    TblSetAnySkey => "alm_tbl_set_any_skey" => "declare void @alm_tbl_set_any_skey(ptr, i64, i64)",
    StrLen => "alm_str_len" => "declare i64 @alm_str_len(ptr)",
    StrConcat => "alm_str_concat" => "declare ptr @alm_str_concat(ptr, ptr)",
    AssertGuard => "alm_assert_guard" => "declare void @alm_assert_guard(i64, ptr)",
    ErrorRaise => "alm_error_raise" => "declare void @alm_error_raise(ptr)",
    StrToNumber => "alm_str_tonumber" => "declare i64 @alm_str_tonumber(ptr)",
    SysAllocCount => "sys_alloc_count" => "declare i64 @sys_alloc_count()",
    SysExecCount => "sys_exec_count" => "declare i64 @sys_exec_count()",
    AsyncCreate => "alm_async_create" => "declare i64 @alm_async_create(ptr)",
    AsyncResume => "alm_async_resume" => "declare i64 @alm_async_resume(i64, ptr)",
    AsyncYield => "alm_async_yield" => "declare i64 @alm_async_yield(i64)",
    AsyncStatus => "alm_async_status" => "declare ptr @alm_async_status(i64)",
    AsyncClose => "alm_async_close" => "declare i64 @alm_async_close(i64)",
    FfiLoad => "alm_ffi_load" => "declare ptr @alm_ffi_load(ptr)",
    FfiArgKind => "alm_ffi_arg_kind" => "declare i64 @alm_ffi_arg_kind(ptr)",
    FfiCall => "alm_ffi_call" => "declare void @alm_ffi_call(ptr, ptr, ptr)",
    AnyPrint => "alm_any_print" => "declare void @alm_any_print(i64, i8)",
    AnyEq => "alm_any_eq" => "declare i32 @alm_any_eq(i64, i64)",
    AnyLen => "alm_any_len" => "declare i64 @alm_any_len(i64)",
    TblLen => "alm_tbl_len" => "declare i64 @alm_tbl_len(ptr)",
    TblHas => "alm_tbl_has" => "declare i64 @alm_tbl_has(ptr, i64)",
    TblBorderSet => "alm_tbl_border_set" => "declare void @alm_tbl_border_set(ptr, i64)",
    AnyFromInt => "alm_any_from_int" => "declare i64 @alm_any_from_int(i64)",
    AnyFromFloat => "alm_any_from_float" => "declare i64 @alm_any_from_float(double)",
    AnyFromBool => "alm_any_from_bool" => "declare i64 @alm_any_from_bool(i8)",
    AnyFromStr => "alm_any_from_str" => "declare i64 @alm_any_from_str(ptr)",
    DbgValue => "llvm.dbg.value" => "declare void @llvm.dbg.value(metadata, metadata, metadata)",
    DivZeroGuard => "alm_div_zero_guard" => "declare void @alm_div_zero_guard(i64)",
    StrRegister => "alm_str_register" => "declare void @alm_str_register(ptr, i64)",
    StrKey => "alm_str_key" => "declare i64 @alm_str_key(ptr)",
    ExecMain => "alm_exec_main" => "declare i32 @alm_exec_main(i32, ptr, i32, ptr)",
    StrIntern => "alm_str_intern" => "declare ptr @alm_str_intern(ptr, i64)",
    PrintInt => "alm_print_int" => "declare void @alm_print_int(i64)",
    PrintFloat => "alm_print_float" => "declare void @alm_print_float(double, i8)",
    PrintBool => "alm_print_bool" => "declare void @alm_print_bool(i1)",
    PrintString => "alm_print_string" => "declare void @alm_print_string(ptr)",
    PrintSep => "alm_print_sep" => "declare void @alm_print_sep()",
    PrintNl => "alm_print_nl" => "declare void @alm_print_nl()",
}

const _: () = assert!(RT_ABI.len() == SymId::ALL.len());

const HEAD: usize = SymId::StrIntern as usize;

pub const ASYNC: [SymId; 5] = [
    SymId::AsyncCreate,
    SymId::AsyncResume,
    SymId::AsyncYield,
    SymId::AsyncStatus,
    SymId::AsyncClose,
];

pub const ANCHOR_GAPS: [SymId; 4] = [SymId::TblNew, SymId::TblSet, SymId::TblGet, SymId::TblFree];

pub const PRINTS: [SymId; 6] = [
    SymId::PrintInt,
    SymId::PrintFloat,
    SymId::PrintBool,
    SymId::PrintString,
    SymId::PrintSep,
    SymId::PrintNl,
];

pub fn decl(id: SymId) -> &'static str {
    RT_ABI[id as usize].1
}

#[derive(Debug)]
pub(super) struct Used {
    needed: [bool; SymId::ALL.len()],
}

impl Default for Used {
    fn default() -> Self {
        Self {
            needed: [false; SymId::ALL.len()],
        }
    }
}

impl Used {
    pub(super) fn need(&mut self, id: SymId) {
        self.needed[id as usize] = true;
    }

    pub(super) fn need_all(&mut self, ids: &[SymId]) {
        for id in ids {
            self.need(*id);
        }
    }

    pub(super) fn has(&self, id: SymId) -> bool {
        self.needed[id as usize]
    }

    pub(super) fn head(&self) -> String {
        let mut head = String::new();
        for &(id, line) in &RT_ABI[..HEAD] {
            if self.has(id) {
                head.push_str(line);
                head.push('\n');
            }
        }
        head
    }
}
