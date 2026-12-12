
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sys_sync.h"
#include "alm_async.h"
#include "state_types.c"

static _Thread_local int32_t t_async_lane = -1;

static void* async_thread_fn(void* argp) {
    AsyncSlot* co = (AsyncSlot*)argp;
    int32_t lane = (int32_t)(co - g_async_slots.slots);
    t_async_lane = lane;

    void* (*x_exec)(void*) = (void* (*)(void*))dlsym(co->lib, "alm_exec");
    void (*x_free)(void*) = (void (*)(void*))dlsym(co->lib, "alm_tbl_free");
    int32_t (*x_exec_id)(void) =
        (int32_t (*)(void))dlsym(co->lib, "alm_rt_exec_id");
    int32_t (*x_kind)(void) = (int32_t (*)(void))dlsym(co->lib, "alm_arg_kind");
    void* (*x_new)(uint64_t, uint8_t) =
        (void* (*)(uint64_t, uint8_t))dlsym(co->lib, "alm_tbl_new");
    void (*x_set)(void*, int64_t, const void*) =
        (void (*)(void*, int64_t, const void*))dlsym(co->lib, "alm_tbl_set");

    if (x_exec == NULL || x_free == NULL) {
        fprintf(stderr,
                "alm async: module lacks alm_exec/alm_tbl_free — idle exit\n");
    } else {
        void* args = NULL;
        if (x_kind != NULL && x_new != NULL && x_set != NULL && x_kind() >= 0) {
            int32_t kind = x_kind();
            /* NaN64: the 16u arm died with the 16-byte cell — every
               scalar row is 8 bytes, bool stays 1 (design §6.1.3). */
            uint64_t esize = (kind == 2) ? 1u : 8u;
            uint32_t in_kind = L(co->in_kind);
            if (kind != 4 && in_kind == 4) {
                /* Ruled at the execution card (NaN64-design.md §6.1):
                   the reverse direction refuses — a tagged spawn table
                   cannot enter a homogeneous row, and pre-15's raw
                   low-u64 forwarding mis-decodes every NaN64 word. */
                fprintf(stderr,
                        "alm fatal: async.resume refuses a tagged spawn — the spawn table "
                        "holds any cells (elem kind 4) but the module's boundary is kind %d; "
                        "a boxed cell cannot enter a scalar row\n",
                        kind);
                abort();
            }
            args = x_new(esize, (uint8_t)((kind & 0x07) << 1));
            if (args != NULL) {
                uint64_t ins[3] = {
                    L_R(co->in_a),
                    L_R(co->in_b),
                    L_R(co->in_c),
                };
                if (kind == 0 || kind == 1) {
                    for (int i = 0; i < 3; i++) x_set(args, i, &ins[i]);
                } else if (kind == 2) {
                    for (int i = 0; i < 3; i++) {
                        uint8_t b = ins[i] ? 1 : 0;
                        x_set(args, i, &b);
                    }
                } else if (kind == 4) {
                    /* The boxed boundary: in_kind 4 rides verbatim (also
                       fixing pre-15's dropped tags for Float/Bool/Str
                       cells); homogeneous lanes box through the callee's
                       own alm_any_from_* (dlsym'd — the pool lives in
                       libalm_async.so, the mint law lives in the module);
                       a null spawn table read in_kind 0 and boxes
                       Int(0), the zero-lane law. */
                    uint64_t (*x_from_int)(int64_t) =
                        (uint64_t (*)(int64_t))dlsym(co->lib, "alm_any_from_int");
                    uint64_t (*x_from_float)(double) =
                        (uint64_t (*)(double))dlsym(co->lib, "alm_any_from_float");
                    uint64_t (*x_from_bool)(uint8_t) =
                        (uint64_t (*)(uint8_t))dlsym(co->lib, "alm_any_from_bool");
                    uint64_t (*x_from_str)(const void*) =
                        (uint64_t (*)(const void*))dlsym(co->lib, "alm_any_from_str");
                    for (int i = 0; i < 3; i++) {
                        uint64_t w = 0;
                        switch (in_kind) {
                            case 4:
                                w = ins[i];
                                break;
                            case 1:
                                if (x_from_float) {
                                    double d;
                                    memcpy(&d, &ins[i], sizeof d);
                                    w = x_from_float(d);
                                }
                                break;
                            case 2:
                                if (x_from_bool) {
                                    w = x_from_bool(ins[i] ? 1 : 0);
                                }
                                break;
                            case 3:
                                if (x_from_str) {
                                    w = x_from_str((const void*)(uintptr_t)ins[i]);
                                }
                                break;
                            case 0:
                            default:
                                if (x_from_int) {
                                    w = x_from_int((int64_t)ins[i]);
                                }
                                break;
                        }
                        x_set(args, i, &w);
                    }
                }
            }
        }
        void* result = x_exec(args);
        if (result != NULL && result != args) x_free(result);
        if (args != NULL) x_free(args);
        if (x_exec_id != NULL) {
            int32_t id = x_exec_id();
            if (id >= 0) alm_async_exec_state_set(id, ALM_ASYNC_EXEC_FINISHED);
        }
    }
    S(co->thread_done, 1);
    return THREAD_RETURN_VAL;
}

static AsyncSlot* async_slot(int32_t id) {
    if (id < 0 || id >= ALM_ASYNC_SLOT_MAX) return NULL;
    return &g_async_slots.slots[id];
}

static void async_slot_retire(AsyncSlot* co, uint32_t from) {
    uint32_t expected = from;
    if (!CXS(co->state, expected, ALM_ASYNC_SLOT_DEAD)) return;
    expected = ALM_ASYNC_SLOT_DEAD;
    CXS(co->state, expected, ALM_ASYNC_SLOT_EMPTY);
}

EXPORT int32_t alm_async_slot_create(void* lib) {
    alm_async_ready();
    for (int i = 0; i < ALM_ASYNC_SLOT_MAX; i++) {
        _Atomic uint32_t* st = &g_async_slots.slots[i].state;
        uint32_t expected = ALM_ASYNC_SLOT_EMPTY;
        if (CXS(*st, expected, ALM_ASYNC_SLOT_CREATED)) {
            g_async_slots.slots[i].lib = lib;
            atomic_init(&g_async_slots.slots[i].thread_done, 0);
            atomic_init(&g_async_slots.slots[i].joined, 0);
            atomic_init(&g_async_slots.slots[i].abort, 0);
            atomic_init(&g_async_slots.slots[i].in_a, 0);
            atomic_init(&g_async_slots.slots[i].in_b, 0);
            atomic_init(&g_async_slots.slots[i].in_c, 0);
            atomic_init(&g_async_slots.slots[i].in_kind, 0);
            atomic_init(&g_async_slots.slots[i].yield_seq, 0);
            g_async_slots.slots[i].held_idx = -1;
            S(g_ring.ready_idx[i], -1);
            S(g_ring.local_read[i], -1);
            FA(g_ring.locked_mask, ~((0xFu << (i * 4))));
            return (int32_t)i;
        }
    }
    return -1;
}

EXPORT void alm_async_slot_send(int32_t id, uint32_t in_kind, uint64_t a, uint64_t b, uint64_t c) {
    AsyncSlot* co = async_slot(id);
    if (co == NULL) return;
    S(co->in_kind, in_kind);
    S_R(co->in_a, a);
    S_R(co->in_b, b);
    S_R(co->in_c, c);
}

EXPORT int32_t alm_async_slot_start(int32_t id) {
    AsyncSlot* co = async_slot(id);
    if (co == NULL) return -1;
    uint32_t expected = ALM_ASYNC_SLOT_CREATED;
    if (CXS(co->state, expected, ALM_ASYNC_SLOT_RUNNING)) {
        co->thread = alm_async_thread_start(async_thread_fn, co);
        if (co->thread == 0) {
            fprintf(stderr,
                    "alm async: lane %d — pthread_create failed; lane retired\n",
                    id);
            S(co->thread_done, 1);
            async_slot_retire(co, ALM_ASYNC_SLOT_RUNNING);
            return -1;
        }
        return id;
    }
    return (L(co->state) == ALM_ASYNC_SLOT_RUNNING || L(co->state) == ALM_ASYNC_SLOT_DEAD)
               ? id
               : -1;
}

EXPORT int64_t alm_async_slot_pull(int32_t id, int32_t* done) {
    AsyncSlot* co = async_slot(id);
    if (co == NULL) {
        if (done != NULL) *done = 1;
        return 0;
    }
    int spin = 0;
    for (;;) {
        int idx = alm_async_stream_next(id);
        if (idx >= 0) {
            if (co->held_idx != -1 && co->held_idx != idx) {
                alm_async_stream_release(id, co->held_idx);
            }
            co->held_idx = idx;
            RingPacket* p = alm_async_stream_packet(idx);
            int64_t value = (int64_t)p->a;
            if (done != NULL) *done = 0;
            return value;
        }
        if (L(co->thread_done) == 1) {
            if (co->held_idx != -1) {
                alm_async_stream_release(id, co->held_idx);
                co->held_idx = -1;
            }
            int32_t expected = 0;
            if (CXS(co->joined, expected, 1)) {
                alm_async_thread_join(co->thread);
            }
            async_slot_retire(co, ALM_ASYNC_SLOT_RUNNING);
            if (done != NULL) *done = 1;
            return 0;
        }
        if (L_R(g_async_slots.shutdown)) {
            if (done != NULL) *done = 1;
            return 0;
        }
        alm_async_spin_wait(&spin);
    }
}

EXPORT int64_t alm_async_slot_yield(uint64_t value) {
    if (value == ALM_ASYNC_DRAIN) return -2;
    int32_t lane = t_async_lane;
    if (lane < 0) return -1;
    AsyncSlot* co = &g_async_slots.slots[lane];
    int spin = 0;
    for (;;) {
        if (L_R(g_async_slots.shutdown) || L_R(co->abort)) return -1;
        int idx = alm_async_stream_acquire(lane);
        if (idx >= 0) {
            RingPacket* p = alm_async_stream_packet(idx);
            uint64_t seq = atomic_fetch_add_explicit(&co->yield_seq, 1,
                                                     memory_order_relaxed) + 1;
            p->seq = seq;
            p->a = value;
            p->b = 0;
            p->c = 0;
            p->crc = seq ^ value;
            alm_async_stream_commit(lane, idx);
            return 0;
        }
        alm_async_spin_wait(&spin);
    }
}

EXPORT uint32_t alm_async_slot_status(int32_t id) {
    AsyncSlot* co = async_slot(id);
    if (co == NULL) return ALM_ASYNC_SLOT_DEAD;
    uint32_t st = L(co->state);
    if (st == ALM_ASYNC_SLOT_RUNNING && L(co->thread_done) == 1) {
        return ALM_ASYNC_SLOT_DEAD;
    }
    return st;
}

EXPORT void alm_async_slot_join(int32_t id) {
    AsyncSlot* co = async_slot(id);
    if (co == NULL) return;
    if (L(co->state) == ALM_ASYNC_SLOT_CREATED) {
        async_slot_retire(co, ALM_ASYNC_SLOT_CREATED);
        return;
    }
    if (L(co->state) != ALM_ASYNC_SLOT_RUNNING) return;
    S(co->abort, 1);
    int spin = 0;
    while (L(co->thread_done) == 0) alm_async_spin_wait(&spin);
    int32_t expected = 0;
    if (CXS(co->joined, expected, 1)) {
        alm_async_thread_join(co->thread);
    }
    async_slot_retire(co, ALM_ASYNC_SLOT_RUNNING);
}

EXPORT void alm_async_slot_quiesce(void) {
    S(g_async_slots.shutdown, 1);
    for (int i = 0; i < ALM_ASYNC_SLOT_MAX; i++) {
        AsyncSlot* co = &g_async_slots.slots[i];
        if (L(co->state) != ALM_ASYNC_SLOT_RUNNING) continue;
        int spin = 0;
        while (L(co->thread_done) == 0) alm_async_spin_wait(&spin);
        int32_t expected = 0;
        if (CXS(co->joined, expected, 1)) {
            alm_async_thread_join(co->thread);
        }
        async_slot_retire(co, ALM_ASYNC_SLOT_RUNNING);
    }
}
