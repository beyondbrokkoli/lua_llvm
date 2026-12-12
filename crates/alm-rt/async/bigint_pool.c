
#include <stdint.h>
#include <stdlib.h>

#include "sys_sync.h"

void alm_async_spin_wait(int* spin_count);


#define BIGINT_POOL_BUCKETS 4096
#define BIGINT_CHUNK_VALUES 1024

typedef struct BigIntNode {
    struct BigIntNode* next;
    int64_t*           slot;   
} BigIntNode;

typedef struct BigIntChunk {
    struct BigIntChunk* next;
    int32_t             used;
    int64_t             values[BIGINT_CHUNK_VALUES];
} BigIntChunk;

static BigIntNode*  pool_buckets[BIGINT_POOL_BUCKETS];
static BigIntChunk* pool_chunks = NULL;

static atomic_flag pool_lock = ATOMIC_FLAG_INIT;

static uint64_t bigint_hash(int64_t v) {
    uint64_t x = (uint64_t)v;
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return x;
}

EXPORT const int64_t* alm_async_bigint_intern(int64_t v) {
    int spin = 0;
    while (TAS(pool_lock)) {
        alm_async_spin_wait(&spin);
    }
    uint64_t h = bigint_hash(v);
    BigIntNode** bucket = &pool_buckets[h % BIGINT_POOL_BUCKETS];
    for (BigIntNode* n = *bucket; n; n = n->next) {
        if (*n->slot == v) {
            CLR(pool_lock);
            return n->slot;
        }
    }
    BigIntNode* node = malloc(sizeof(BigIntNode));
    if (!node) {
        CLR(pool_lock);
        return NULL;
    }
    if (pool_chunks == NULL || pool_chunks->used == BIGINT_CHUNK_VALUES) {
        BigIntChunk* chunk = malloc(sizeof(BigIntChunk));
        if (!chunk) {
            free(node);
            CLR(pool_lock);
            return NULL;
        }
        chunk->next = pool_chunks;
        chunk->used = 0;
        pool_chunks = chunk;
    }
    int64_t* slot = &pool_chunks->values[pool_chunks->used++];
    *slot = v;
    node->slot = slot;
    node->next = *bucket;
    *bucket = node;
    CLR(pool_lock);
    return slot;
}
