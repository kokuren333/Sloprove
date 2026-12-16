/* Local, fixed-input differential replay. No console commands or file input. */
#include "max8.h"

#ifdef MAX8_GUEST
/* Reuse the small image's UART, counters, probes and complete boot test. */
#include "kernel.c"
#else
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long U;
static void require(int ok) { if (!ok) abort(); }
static void say(const char *s) { fputs(s, stdout); }
static void put(char c) { putchar(c); }
static void num(U n) { printf("%lu", n); }
static U counter(void) { return 0; }
#endif

static void field(U n) { put(' '); num(n); }

/* An independent right-to-left scan also checks where ties ended up. */
static void check_window(const Max8 *s, enum Path path, const int32_t *x,
                         int start, int32_t out) {
    int pos = WIDTH - 1;
    for (int j = pos - 1; j >= 0; --j)
        if (x[j] > x[pos]) pos = j;
    require(path != REFUSED && out == x[pos]);
    require(s->valid == (path != FULL_SCAN));
    if (s->valid) {
        require(s->previous == start && s->winner == start + pos);
        for (int i = 0; i < WIDTH; ++i)
            require(s->ring[(start + i) % WIDTH] == x[i]);
    }
}

static void fixture(enum Strategy mode) {
    static const int32_t values[] = {6,7,8,0,-1,5,2,3,4,1,0,9,8,7,6,5,4,3,2,1};
    static const int starts[] = {0,1,3,11,12};
    static const int expected[] = {8,8,5,9,8};
    Samples src = {values, 0, 20};
    Max8 s;
    reset_max8(&s);
    say("fixture"); field(mode);
    int32_t out = -1;
    for (int i = 0; i < 5; ++i) {
        int a = starts[i];
        enum Path p = max8_step(&s, mode, src, a, &out);
        check_window(&s, p, values + a, a, out);
        require(out == expected[i]);
        field(out);
    }
    put('\n');

    /* Exercise refusal with a warm policy and a previously published value. */
    reset_max8(&s);
    for (int i = 0; i <= 2; ++i)
        require(max8_step(&s, mode, src, i, &out) && out == 8);
    static const int bad[][3] = {
        {0,20,-1}, {0,20,13}, {0,20,INT32_MAX}, {0,20,INT32_MIN},
        {0,7,0}, {0,-1,0}, {-1,8,0}, {1,8,0}, {0,MAX_LENGTH+1,0},
        {INT32_MAX,8,0}, {MAX_LENGTH-7,8,MAX_LENGTH-7}
    };
    for (unsigned i = 0; i < sizeof bad / sizeof bad[0]; ++i) {
        Samples invalid = {values, bad[i][0], bad[i][1]};
        require(max8_step(&s, mode, invalid, bad[i][2], &out) == REFUSED);
        require(out == 8 && s.previous == (mode == REFERENCE ? -1 : 2));
        require(s.next_cache == (mode == CAUSAL));
        check_window(&s, mode == REFERENCE ? FULL_SCAN : COLD, values + 2, 2, out);
    }
    enum Path again = max8_step(&s, mode, src, 2, &out);
    require(again == (mode == REFERENCE ? FULL_SCAN : HIT) && out == 8);

    /* A formerly smaller retained sample becomes the unique maximum.
       Restore the negative tie on the following call. */
    int32_t edge[12];
    for (int i = 0; i < 12; ++i) edge[i] = INT32_MIN;
    edge[6] = edge[7] = -2;
    reset_max8(&s);
    for (int i = 0; i <= 4; ++i) {
        if (i == 3) edge[4] = INT32_MAX;
        if (i == 4) edge[4] = INT32_MIN;
        enum Path path = max8_step(&s, mode, (Samples){edge, 0, 12}, i, &out);
        check_window(&s, path, edge + i, i, out);
        require(out == (i == 3 ? INT32_MAX : -2));
        if (i >= 3) require(path == (mode == REFERENCE ? FULL_SCAN : CHANGED));
    }
}

/* These fixtures contain only i32 extremes. Encode each position exactly
   to keep both the input and the physical ring within the UART budget. */
static unsigned extreme_mask(const int32_t *x, int count) {
    unsigned mask = 0;
    for (int j = 0; j < count; ++j) {
        require(x[j] == INT32_MIN || x[j] == INT32_MAX);
        if (x[j] == INT32_MAX) mask |= 1u << j;
    }
    return mask;
}

/* The last two runs replay the same tail, first without the bad request
   and then with it. Starts and origins are relative to each fixture base. */
static void reversals(enum Strategy mode) {
    enum { REPEAT, OVERLAP, CONTROL, RECOVERY };
    static const uint8_t starts[][9] = {
        {0,1,2,1,1,2,3,4}, {0,1,2,1,2,3,4,0}, {0,1,2,3,4,5,3,4,3}
    };
    static const uint8_t origins[] = {0,1,0,2,4,3,1,3,0};
    for (int test = REPEAT; test <= RECOVERY; ++test) {
        int tail = test >= CONTROL;
        int base = tail ? MAX_LENGTH - 12 : 0;
        const uint8_t *moves = starts[tail ? CONTROL : test];
        int32_t x[12], out = 0;
        for (int j = 0; j < 12; ++j) x[j] = INT32_MIN;
        x[tail ? 5 : 4] = x[tail ? 7 : 8] = INT32_MAX;
        Max8 s;
        reset_max8(&s);
        for (int i = 0; i < 8 + tail; ++i) {
            int reject = tail && i == 5;
            if (test == CONTROL && reject) continue;
            int a = moves[i];
            int offset = tail ? origins[i] : 0;
            Samples src = {x + offset, base + offset, 12 - offset};
            if (test == REPEAT && i == 4) x[8] = INT32_MIN;
            if (test == OVERLAP && i == 3) x[2] = INT32_MAX;
            if (tail && i == 6) x[7] = INT32_MIN;
            unsigned mask = extreme_mask(x, 12);
            if (reject) out = 42;
            enum Path p = max8_step(&s, mode, src, base + a, &out);
            if (reject) {
                require(p == REFUSED && out == 42 && s.valid == (mode != REFERENCE));
            } else {
                check_window(&s, p, x + a, base + a, out);
            }
            say("reverse"); field(mode); field(test); field(i); field(base + a);
            field(src.origin); field(src.count); field(mask);
            field((uint32_t)out); field(p); field((uint32_t)s.previous); field(s.next_cache);
            if (s.valid) {
                field(s.winner);
                field(extreme_mask(s.ring, WIDTH));
            }
            put('\n');
        }
    }
}

/* For each displacement mutate every possible retained position separately.
   A non-winning edit must invalidate even if it leaves the answer unchanged. */
static void overlap_tests(void) {
    int32_t x[24], out = 0;
    Samples src = {x, 0, 24};
    Max8 s;
    for (int a = 0; a <= 16; ++a) {
        int left = a > 8 ? a : 8;
        int right = a < 8 ? a + 8 : 16;
        for (int edit = left - 1; edit < right; ++edit) {
            for (int i = 0; i < 24; ++i) x[i] = INT32_MIN;
            x[left] = INT32_MAX;
            reset_max8(&s);
            require(max8_step(&s, CACHED, src, 8, &out) == COLD);
            check_window(&s, COLD, x + 8, 8, out);
            if (edit >= left) x[edit] = -1;
            enum Path p = max8_step(&s, CACHED, src, a, &out);
            require(p == (left == right ? EXPIRED : edit < left ? HIT : CHANGED));
            check_window(&s, p, x + a, a, out);
            require(max8_step(&s, CACHED, src, a, &out) == HIT);
            check_window(&s, HIT, x + a, a, out);
        }
    }
    for (int i = 0; i < 24; ++i) x[i] = INT32_MIN;
    x[0] = x[1] = x[7] = x[8] = INT32_MAX;
    static const int moves[] = {0, 1, 2, 1, 0, 9};
    static const enum Path paths[] = {COLD, HIT, HIT, HIT, EXPIRED, EXPIRED};
    reset_max8(&s);
    for (int i = 0; i < 6; ++i) {
        int a = moves[i];
        enum Path p = max8_step(&s, CACHED, src, a, &out);
        require(p == paths[i]);
        check_window(&s, p, x + a, a, out);
    }
}

/* Identical completed starts, different next requests. The decision must
   still agree at the split, including when both requests are cache misses. */
static void prefix_tests(void) {
    static const int32_t x[24] = {0};
    Samples src = {x, 0, 24};
    for (int split = 1; split <= 8; ++split) {
        for (int a = split; a <= split + 7; a += 7) {
            Max8 fork;
            reset_max8(&fork);
            int32_t out = -1;
            for (int i = 0; i < split; ++i)
                require(max8_step(&fork, CAUSAL, src, i, &out));
            enum Path p = max8_step(&fork, CAUSAL, src, a, &out);
            require(p == (split == 1 ? FULL_SCAN : split == 2 ? COLD :
                          a == split ? HIT : EXPIRED));
            check_window(&fork, p, x + a, a, out);
            p = max8_step(&fork, CAUSAL, src, a, &out);
            require(p == (a != split ? FULL_SCAN : split == 1 ? COLD : HIT));
        }
    }
}

/* A periodic public stream fits the small image. The absolute coordinates
   do not wrap. Each 8-sample slice is presented through the same bounded API. */
static int32_t period[256 + WIDTH - 1];
static int stride(int block, int i) {
    if (block < 0) return 8;
    if (block == 0) return 1;
    return (i / block) % 2 ? 8 : 1;
}

/* Zero selects the public period. Nonzero seeds generate fresh samples
   on demand. Only retained samples carry edits forward, never the cache. */
typedef struct {
    int start;
    uint32_t state;
    int32_t x[WIDTH];
} Stream;

static const int32_t *next_window(Stream *stream, int block, int i) {
    int step = i ? stride(block, i-1) : WIDTH;
    if (i) stream->start += step;
    uint32_t v = stream->state;
    if (!v) return &period[stream->start % 256];

    int32_t *x = stream->x;
    for (int j = 0; j < WIDTH - step; ++j) x[j] = x[j + step];
    for (int j = WIDTH - step; j < WIDTH; ++j) {
        v ^= v << 13;
        v ^= v >> 17;
        v ^= v << 5;
        x[j] = (int32_t)(v >> 1) - (1 << 30);
    }
    stream->state = v;
    if (step == 1 && i % 5 == 0) {
        int j = i % 7;
        int32_t edit = i % 2 ? INT32_MAX : INT32_MIN;
        x[j] = x[j] == edit ? -1 - edit : edit;
    }
    return x;
}

static uint32_t append(uint32_t digest, int32_t out, enum Path path) {
    return (digest * 31u + (uint32_t)out) * 31u + path;
}

/* A second, cold traversal includes dispatch and the ordered result sink,
   with no per-call counters, oracle, event totals or UART in the interval. */
__attribute__((noinline))
static U measure(enum Strategy mode, int block, uint32_t seed, uint32_t expected) {
    Max8 s;
    volatile uint32_t result;
    U begin = counter();
    reset_max8(&s);
    Stream stream;
    stream.start = 0;
    stream.state = seed;
    uint32_t digest = 0;
    for (int i = 0; i <= 1024; ++i) {
        const int32_t *x = next_window(&stream, block, i);
        Samples src = {x, stream.start, WIDTH};
        int32_t out = 0;
        enum Path path = max8_step(&s, mode, src, stream.start, &out);
        digest = append(digest, out, path);
    }
    result = digest;
    U total = counter() - begin;
    require(result == expected);
    return total;
}

static void profile(enum Strategy mode, int block, uint32_t seed) {
    U begin = counter();
    Max8 s;
    Stream stream;
    stream.start = 0;
    stream.state = seed;
    int was_cache = 0, switches = 0;
    unsigned counts[HIT+1] = {0};
    uint32_t digest = 0, input = 0;
    reset_max8(&s);
    for (int i = 0; i <= 1024; ++i) {
        const int32_t *x = next_window(&stream, block, i);
        int start = stream.start;
        input = input * 31u + (uint32_t)start;
        for (int j = 0; j < WIDTH; ++j) input = input * 31u + (uint32_t)x[j];
        Samples src = {x, start, WIDTH};
        int32_t out = 0;
        enum Path path = max8_step(&s, mode, src, start, &out);
        check_window(&s, path, x, start, out);
        ++counts[path];
        int cache = path != FULL_SCAN;
        switches += i && cache != was_cache;
        was_cache = cache;
        digest = append(digest, out, path);
    }
    U checked = counter() - begin;
    U total = measure(mode, block, seed, digest);
    say("trace"); field(mode); field(block + 1); field(seed); field(input);
    for (int i = FULL_SCAN; i <= HIT; ++i) field(counts[i]);
    field(switches); field(digest); field(checked); field(total); put('\n');
}

static void replay_max8(void) {
    static const int blocks[] = {0,-1,1,8,64,512};
    /* First six int(random() * 2^32) draws from Random(20261216). */
    static const uint32_t seeds[] = {
        327286606u, 879739288u, 2368197104u, 2699133177u, 3931700375u, 2132351835u
    };
    overlap_tests();
    prefix_tests();
    for (int i = 0; i < 256 + WIDTH - 1; ++i) {
        int j = i % 256;
        period[i] = (j * j + 17 * j + 3) % 53 - 26;
    }
    for (int mode = REFERENCE; mode <= CAUSAL; ++mode) {
        fixture(mode);
        reversals(mode);
        for (int b = 0; b < 6; ++b) profile(mode, blocks[b], 0);
        for (int b = 0; b < 6; ++b) profile(mode, blocks[b], seeds[b]);
    }
    say("max8 PASS\n");
}

#ifdef MAX8_GUEST
/* Only this diagnostic image calls the harness from boot.S. Run a signed
   probe first, then require the unchanged small kernel to finish normally. */
void max8_boot(void) {
    require(passed(probe(-103)));
    replay_max8();
    kernel();
}
#else
int main(void) { replay_max8(); }
#endif
