/* Test candidate only. Each call receives a stable contiguous part of a
   signed stream. Its first sample has absolute index origin. */
#include <stdint.h>

enum { WIDTH = 8, MAX_LENGTH = 8200 };
enum Strategy { REFERENCE, CACHED, CAUSAL };
enum Path { REFUSED, FULL_SCAN, COLD, EXPIRED, CHANGED, HIT };
typedef struct {
    const int32_t *data;
    int origin, count;
} Samples;
typedef struct {
    int32_t ring[WIDTH];
    int previous, winner;
    int valid, next_cache;
} Max8;

static void reset_max8(Max8 *s) {
    s->previous = -1;
    s->valid = s->next_cache = 0;
}

static int32_t full_max8(const int32_t *x) {
    int32_t best = x[0];
    for (int j = 1; j < WIDTH; ++j)
        if (x[j] > best) best = x[j];
    return best;
}

/* The caller owns the storage, resets between strategies and keeps state
   and output disjoint from the input. Only a valid cache has a winner. */
__attribute__((noinline))
static enum Path max8_step(Max8 *s, enum Strategy mode, Samples src, int start,
                          int32_t *out) {
    if (!src.data || src.origin < 0 || src.origin > MAX_LENGTH ||
        src.count < WIDTH || src.count > MAX_LENGTH - src.origin ||
        start < src.origin || start > src.origin + src.count - WIDTH)
        return REFUSED;

    const int32_t *x = src.data + (start - src.origin);
    if (mode == REFERENCE) {
        *out = full_max8(x);
        return FULL_SCAN;
    }

    int reuse = mode == CACHED || s->next_cache;
    int prev = s->previous;
    if (mode == CAUSAL) {
        /* This observation can affect only the following request. */
        s->next_cache = prev >= 0 && start == prev + 1;
    }
    s->previous = start;
    if (!reuse) {
        s->valid = 0;
        *out = full_max8(x);
        return FULL_SCAN;
    }

    int end = start + WIDTH;
    int lo = start, hi = end;
    enum Path path = COLD;
    if (s->valid) {
        path = EXPIRED;
        if (start <= s->winner && s->winner < end) {
            int left = start > prev ? start : prev;
            int right = end < prev + WIDTH ? end : prev + WIDTH;
            int i = left;
            while (i < right && s->ring[i % WIDTH] == x[i - start]) ++i;
            if (i == right) {
                path = HIT;
                /* The new samples form just one contiguous interval. */
                if (start >= prev) lo = right;
                else hi = left;
            } else {
                path = CHANGED;
            }
        }
    }
    /* Every miss replaces the entire snapshot. A surviving maximum is
       rightmost in the intersection. An equal incoming value wins only
       to its right, including when the stream moves backwards. */
    int pos = path == HIT ? s->winner : start;
    int32_t best = path == HIT ? s->ring[pos % WIDTH] : x[0];
    for (int i = lo; i < hi; ++i) {
        int32_t v = x[i - start];
        s->ring[i % WIDTH] = v;
        if (v > best || (v == best && i > pos)) {
            best = v;
            pos = i;
        }
    }
    s->winner = pos;
    s->valid = 1;
    *out = best;
    return path;
}
