#ifndef ALM_ASYNC_H
#define ALM_ASYNC_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ALM_ASYNC_MAX_WINDOWS 4
#define ALM_ASYNC_RING_SIZE   16


#define ALM_ASYNC_EXEC_MAX          8
#define ALM_ASYNC_EXEC_NAME_MAX     56

#define ALM_ASYNC_EXEC_EMPTY    0u
#define ALM_ASYNC_EXEC_BOOTING  1u
#define ALM_ASYNC_EXEC_RUNNING  2u
#define ALM_ASYNC_EXEC_FINISHED 3u
#define ALM_ASYNC_EXEC_FAILED   4u

#define ALM_ASYNC_EXEC_F_EXE 0x1u   /* --exe alm binary (alm_exec_main world) */
#define ALM_ASYNC_EXEC_F_SO  0x2u   /* alm shared module (driven over the C ABI) */

typedef struct {
    uint64_t seq;
    uint64_t a;
    uint64_t b;
    uint64_t c;
    uint64_t crc;
} RingPacket;

void alm_async_init_mailbox(void);

int  alm_async_stream_acquire(int win_id);
void alm_async_stream_commit(int win_id, int idx);
void alm_async_stream_release(int win_id, int idx);
int  alm_async_stream_next(int win_id);
void alm_async_stream_dump(int win_id);
RingPacket* alm_async_stream_packet(int idx);

void alm_async_spin_wait(int* spin_count);

uint8_t alm_async_key_get(int win_id, int key);
void    alm_async_key_set(int win_id, int key, uint8_t val);
float   alm_async_mouse_dx_get(int win_id);
void    alm_async_mouse_delta_set(int win_id, float dx, float dy);
int     alm_async_running_get(void);
void    alm_async_running_set(int running);

void        alm_async_ready(void);
int32_t     alm_async_exec_register(const char* name, uint32_t flags);
const char* alm_async_exec_name(int32_t id);
uint32_t    alm_async_exec_state_get(int32_t id);
void        alm_async_exec_state_set(int32_t id, uint32_t state);
uint32_t    alm_async_exec_flags_get(int32_t id);
void        alm_async_exec_census_set(int32_t id, int64_t live, int64_t total);
int32_t     alm_async_exec_count(void);
void        alm_async_exec_dump(void);


#define ALM_ASYNC_SLOT_MAX ALM_ASYNC_MAX_WINDOWS   /* one ring lane per async slot */

#define ALM_ASYNC_SLOT_EMPTY   0u
#define ALM_ASYNC_SLOT_CREATED 1u   /* context ready, thread not started */
#define ALM_ASYNC_SLOT_RUNNING 2u   /* pthread live (or finished, pre-join) */
#define ALM_ASYNC_SLOT_DEAD    3u   /* joined, slot recyclable */

/* The drain word — a reserved NaN64 cell tag (0x0005, payload 0), so it
 * can never collide with a valid encoded value. Mirrors
 * alm-abi's ALM_ASYNC_DRAIN. */
#define ALM_ASYNC_DRAIN UINT64_C(0x0005000000000000)

vmath_thread_t alm_async_thread_start(void* (*func)(void*), void* arg);
void           alm_async_thread_join(vmath_thread_t thread);

int32_t  alm_async_slot_create(void* lib);
void     alm_async_slot_send(int32_t id, uint32_t in_kind, uint64_t a, uint64_t b, uint64_t c);
int32_t  alm_async_slot_start(int32_t id);
int64_t  alm_async_slot_pull(int32_t id, int32_t* done);
int64_t  alm_async_slot_yield(uint64_t value);
uint32_t alm_async_slot_status(int32_t id);
void     alm_async_slot_join(int32_t id);
void     alm_async_slot_quiesce(void);

const uint8_t* alm_async_str_intern(const uint8_t* s, size_t len);
const int64_t* alm_async_bigint_intern(int64_t v);
void           alm_async_str_register(const uint8_t** strtab, int64_t n);

#ifdef __cplusplus
}
#endif

#endif
