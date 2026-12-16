#include <lean/lean.h>
#ifdef NDEBUG
#error "Assertions are required for this test"
#endif
#include <assert.h>
#include <stdio.h>
#include <inttypes.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *lean_io_get_num_heartbeats(void);
extern lean_object *lean_io_set_heartbeats(lean_object *);
extern uint64_t count(void) __asm__("_ZN4lean18get_num_heartbeatsEv");

static void set(uint64_t x) {
    lean_dec(lean_io_set_heartbeats(lean_uint64_to_nat(x)));
    assert(count() == x);
}
// Model the caller's preconditions. Never pass invalid sizes to the runtime.
static lean_object *checked_core(unsigned size) {
    if (size == 0 || size > MI_SMALL_SIZE_MAX || size % LEAN_OBJECT_SIZE_DELTA != 0)
        return NULL;
    return lean_alloc_small_object_core(size);
}

int main(void) {
    _Static_assert(sizeof(void*) == 8 && MI_SMALL_SIZE_MAX == 1024 && LEAN_OBJECT_SIZE_DELTA == 8, "LP64 mimalloc only");
    lean_initialize_runtime_module();
    set(7);
    assert(!checked_core(0) && !checked_core(9) && !checked_core(1032));
    assert(count() == 7);
    lean_object *first = checked_core(8);
    assert(first && first->m_cs_sz == 8 && count() == 8);
    lean_free_small_object(first);
    for (unsigned i=1; i<=1024; ++i) {
        set(UINT64_MAX);
        lean_object *o=lean_alloc_small_object(i);
        assert(count()==0 && o->m_cs_sz == (i+7)/8*8);
        lean_free_small_object(o);
    }
    puts("1024 sizes matched, one charge with wrap");
    const uint64_t b=UINT64_C(1)<<63;
    const uint64_t xs[]={0,b-3,b-2,b-1,b,b+1,UINT64_MAX};
    for (unsigned j=0;j<sizeof(xs)/sizeof(xs[0]);++j) {
        uint64_t x=xs[j];
        set(x);
        lean_object *v=lean_io_get_num_heartbeats();
        uint64_t after=count();
        assert(lean_uint64_of_nat(v)==x && after==x+(x>=b));
        // A split counter would incorrectly predict no allocation on a boxed read.
        if (x>=b) assert(after!=x);
        lean_dec(v);
        printf("%" PRIu64 " -> %" PRIu64 "\n", x,after);
    }
    lean_object *h=lean_nat_shiftl(lean_box(1),lean_box(64));
    lean_object *v=lean_nat_add(h,lean_box(13));
    lean_dec(h);
    lean_dec(lean_io_set_heartbeats(v));
    assert(count()==13);
    lean_object *next = checked_core(1024);
    assert(next && count() == 14);
    lean_free_small_object(next);
    puts("high limb discarded");
}
