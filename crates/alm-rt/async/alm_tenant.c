
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sys_sync.h"
#include "alm_async.h"
#include "state_types.c"

static _Atomic int g_async_init = 0;
static _Atomic int g_atexit_installed = 0;

static void ensure_init(void) {
    if (L_R(g_async_init) == 2) return;
    int expected = 0;
    if (CXS(g_async_init, expected, 1)) {
        alm_async_init_mailbox();
        for (int i = 0; i < ALM_ASYNC_EXEC_MAX; i++) {
            atomic_init(&g_execs.slots[i].state, ALM_ASYNC_EXEC_EMPTY);
            atomic_init(&g_execs.slots[i].flags, 0);
            atomic_init(&g_execs.slots[i].census_live, 0);
            atomic_init(&g_execs.slots[i].census_total, 0);
            g_execs.slots[i].name[0] = '\0';
        }
        atomic_init(&g_async_slots.shutdown, 0);
        for (int i = 0; i < ALM_ASYNC_SLOT_MAX; i++) {
            atomic_init(&g_async_slots.slots[i].state, ALM_ASYNC_SLOT_EMPTY);
            atomic_init(&g_async_slots.slots[i].thread_done, 0);
            atomic_init(&g_async_slots.slots[i].joined, 0);
            atomic_init(&g_async_slots.slots[i].in_a, 0);
            atomic_init(&g_async_slots.slots[i].in_b, 0);
            atomic_init(&g_async_slots.slots[i].in_c, 0);
            atomic_init(&g_async_slots.slots[i].yield_seq, 0);
        }
        S(g_async_init, 2);
    } else {
        int spin = 0;
        while (L(g_async_init) != 2) alm_async_spin_wait(&spin);
    }
}

EXPORT void alm_async_ready(void) {
    ensure_init();
}

__attribute__((constructor))
static void alm_async_ctor(void) {
    ensure_init();
}


static void exit_report(void) {
    alm_async_slot_quiesce();
    if (getenv("ALM_RT_DUMP")) {
        alm_async_exec_dump();
    }
    int64_t leaked = 0;
    for (int i = 0; i < ALM_ASYNC_EXEC_MAX; i++) {
        ExecSlot* s = &g_execs.slots[i];
        if (L(s->state) == ALM_ASYNC_EXEC_EMPTY) continue;
        leaked += L_R(s->census_live);
    }
    if (leaked > 0) {
        fprintf(stderr, "alm leak error: %lld allocation(s) leaked at exit\n",
                (long long)leaked);
    }
}

static void install_exit_report(void) {
    int expected = 0;
    if (CXS(g_atexit_installed, expected, 1)) {
        atexit(exit_report);
    }
}


EXPORT int32_t alm_async_exec_register(const char* name, uint32_t flags) {
    ensure_init();
    for (int i = 0; i < ALM_ASYNC_EXEC_MAX; i++) {
        _Atomic uint32_t* st = &g_execs.slots[i].state;
        uint32_t expected = ALM_ASYNC_EXEC_EMPTY;
        if (CXS(*st, expected, ALM_ASYNC_EXEC_BOOTING)) {
            ExecSlot* s = &g_execs.slots[i];
            const char* src = name ? name : "?";
            size_t n = 0;
            for (; n < ALM_ASYNC_EXEC_NAME_MAX - 1 && src[n] != '\0'; n++) {
                s->name[n] = src[n];
            }
            s->name[n] = '\0';
            S_R(s->flags, flags);
            S_R(s->census_live, 0);
            S_R(s->census_total, 0);
            S(*st, ALM_ASYNC_EXEC_RUNNING);
            install_exit_report();
            return (int32_t)i;
        }
    }
    return -1;
}

EXPORT const char* alm_async_exec_name(int32_t id) {
    if (id < 0 || id >= ALM_ASYNC_EXEC_MAX) return "";
    if (L(g_execs.slots[id].state) == ALM_ASYNC_EXEC_EMPTY) return "";
    return g_execs.slots[id].name;
}

EXPORT uint32_t alm_async_exec_state_get(int32_t id) {
    if (id < 0 || id >= ALM_ASYNC_EXEC_MAX) return ALM_ASYNC_EXEC_EMPTY;
    return L(g_execs.slots[id].state);
}

EXPORT void alm_async_exec_state_set(int32_t id, uint32_t state) {
    if (id < 0 || id >= ALM_ASYNC_EXEC_MAX) return;
    if (state < ALM_ASYNC_EXEC_BOOTING || state > ALM_ASYNC_EXEC_FAILED) return;
    S(g_execs.slots[id].state, state);
}

EXPORT uint32_t alm_async_exec_flags_get(int32_t id) {
    if (id < 0 || id >= ALM_ASYNC_EXEC_MAX) return 0;
    return L_R(g_execs.slots[id].flags);
}

EXPORT void alm_async_exec_census_set(int32_t id, int64_t live, int64_t total) {
    if (id < 0 || id >= ALM_ASYNC_EXEC_MAX) return;
    S_R(g_execs.slots[id].census_live, live);
    S_R(g_execs.slots[id].census_total, total);
}

EXPORT int32_t alm_async_exec_count(void) {
    ensure_init();
    int32_t n = 0;
    for (int i = 0; i < ALM_ASYNC_EXEC_MAX; i++) {
        if (L(g_execs.slots[i].state) != ALM_ASYNC_EXEC_EMPTY) n++;
    }
    return n;
}

EXPORT void alm_async_exec_dump(void) {
    ensure_init();
    static const char* words[] = {
        "EMPTY", "BOOTING", "RUNNING", "FINISHED", "FAILED",
    };
    fprintf(stderr, "--- ALM EXEC REGISTRY (%d registered) ---\n",
            (int)alm_async_exec_count());
    for (int i = 0; i < ALM_ASYNC_EXEC_MAX; i++) {
        uint32_t st = L(g_execs.slots[i].state);
        if (st == ALM_ASYNC_EXEC_EMPTY) continue;
        const char* w = (st <= ALM_ASYNC_EXEC_FAILED) ? words[st] : "?";
        fprintf(stderr,
                "  exec[%d] %-24s state=%-8s flags=0x%x live=%lld total=%lld\n",
                i, g_execs.slots[i].name, w, L_R(g_execs.slots[i].flags),
                (long long)L_R(g_execs.slots[i].census_live),
                (long long)L_R(g_execs.slots[i].census_total));
    }
}

