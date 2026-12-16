#include <lean/lean.h>
typedef lean_object O;
extern _Noreturn void stop(const char*);
#define check(x) do{if(!(x)) stop("RUNTIME " #x);}while(0)
static _Alignas(16) unsigned char pool[65536];
size_t footprint;
static int live;
O *lean_alloc_object(size_t n){
 check(n>=8 && n<=4096);
 size_t sz=(n+15)&~15ul;
 check(footprint<=sizeof pool-sz);
 O *p=(O*)(pool+footprint); footprint+=sz;
 p->m_cs_sz=(n+7)&~7ul;
 return p;
}
O *lean_alloc_small_object_core(unsigned n){return lean_alloc_object(n);}
void lean_free_object(O *p){
 check((uintptr_t)p>=(uintptr_t)pool && (uintptr_t)p<(uintptr_t)pool+footprint);
 check(p->m_rc==1);
 p->m_rc=0; // monotonic arena: storage retired until machine reset
}
static void children(O *p,void(*visit)(O*)){
 if(lean_is_ctor(p)){
  for(unsigned j=0;j<lean_ctor_num_objs(p);j++)visit(lean_ctor_get(p,j));
 }else if(lean_is_closure(p)){
  for(unsigned j=0;j<lean_closure_num_fixed(p);j++)visit(lean_closure_get(p,j));
 }else check(p->m_tag==LeanMPZ || p->m_tag==LeanString || p->m_tag==LeanScalarArray);
}
void lean_dec_ref_cold(O*p){check(p->m_rc==1);children(p,lean_dec);lean_free_object(p);}
void lean_mark_persistent(O*p){
 if(lean_is_scalar(p)||!p->m_rc)return;
 check(p->m_rc>0);p->m_rc=0;children(p,lean_mark_persistent);
}
void lean_notify_assert(const char*f,int line,const char*c){stop(c);}
O*lean_obj_once_cold(O**a,lean_once_cell_t*t,O*(*fn)(void)){
 check(t->state==0);t->state=2;*a=fn();lean_mark_persistent(*a);t->state=1;return *a;
}
size_t lean_usize_once_cold(size_t*a,lean_once_cell_t*t,size_t(*fn)(void)){
 check(t->state==0);t->state=2;*a=fn();t->state=1;return *a;
}
O*lean_system_platform_nbits(O*u){lean_dec(u);return lean_box(sizeof(void*)*8);}
static O*apply(O*f,O*a,O*b,unsigned count){
 check(lean_is_closure(f));
 unsigned k=lean_closure_num_fixed(f),n=lean_closure_arity(f);
 check(n<=4 && k+count<=n);
 O*v[4];void*fn=lean_closure_fun(f);
 for(unsigned j=0;j<k;j++){v[j]=lean_closure_get(f,j);lean_inc(v[j]);}
 v[k]=a;if(count==2)v[k+1]=b;
 lean_dec(f);
 if(k+count<n){
  O*g=lean_alloc_closure(fn,n,k+count);
  for(unsigned j=0;j<k+count;j++)lean_closure_set(g,j,v[j]);
  return g;
 }
 if(n==1)return ((O*(*)(O*))fn)(v[0]);
 if(n==2)return ((O*(*)(O*,O*))fn)(v[0],v[1]);
 if(n==3)return ((O*(*)(O*,O*,O*))fn)(v[0],v[1],v[2]);
 return ((O*(*)(O*,O*,O*,O*))fn)(v[0],v[1],v[2],v[3]);
}
O*lean_apply_1(O*f,O*a){return apply(f,a,0,1);}
O*lean_apply_2(O*f,O*a,O*b){return apply(f,a,b,2);}
// Closed numeric representation. No GMP objects may cross this boundary.
typedef __int128 I;
typedef struct {O h; I x;} Big;
#define LIMIT (((I)1<<100)-1)
static I readnum(O*p,bool sign){
 if(lean_is_scalar(p))return sign?(I)lean_scalar_to_int64(p):(I)lean_unbox(p);
 check(p->m_tag==LeanMPZ);return ((Big*)p)->x;
}
static O*pack(I x,bool sign){
 check(x>=-LIMIT && x<=LIMIT && (sign || x>=0));
 if(sign && x>=LEAN_MIN_SMALL_INT && x<=LEAN_MAX_SMALL_INT)return lean_box((unsigned)(int)x);
 if(!sign && x<=LEAN_MAX_SMALL_NAT)return lean_box((size_t)x);
 Big*p=(Big*)lean_alloc_object(sizeof(Big));p->h.m_rc=1;p->h.m_tag=LeanMPZ;p->x=x;return &p->h;
}
static I mul(I a,I b){
 I z=0;bool neg=b<0;if(neg)b=-b;
 while(b){if(b&1)z+=a;check(z>=-LIMIT&&z<=LIMIT);b>>=1;if(b){a+=a;check(a>=-LIMIT&&a<=LIMIT);}}
 return neg?-z:z;
}
#define N(a) readnum(a,false)
#define Z(a) readnum(a,true)
O*lean_big_int64_to_int(int64_t x){return pack(x,true);}
O*lean_big_size_t_to_int(size_t x){return pack(x,true);}
O*lean_big_usize_to_nat(size_t x){return pack(x,false);}
O*lean_big_int_to_nat(O*a){I x=Z(a);lean_dec(a);return pack(x<0?0:x,false);}
O*lean_cstr_to_nat(const char*s){
 I x=0;check(*s);
 while(*s){check(*s>='0'&&*s<='9');x=mul(x,10)+(*s++-'0');check(x<=LIMIT);}
 return pack(x,false);
}
O*lean_int_big_neg(O*a){return pack(-Z(a),true);}
O*lean_int_big_add(O*a,O*b){return pack(Z(a)+Z(b),true);}
O*lean_int_big_sub(O*a,O*b){return pack(Z(a)-Z(b),true);}
O*lean_int_big_mul(O*a,O*b){return pack(mul(Z(a),Z(b)),true);}
O*lean_nat_big_add(O*a,O*b){return pack(N(a)+N(b),false);}
O*lean_nat_big_sub(O*a,O*b){I x=N(a)-N(b);return pack(x<0?0:x,false);}
O*lean_nat_big_mod(O*a,O*b){
 I x=N(a),y=N(b),r=0;if(!y)return pack(x,false);
 for(int j=99;j>=0;j--){r=r*2+((x>>j)&1);if(r>=y)r-=y;}
 return pack(r,false);
}
O*lean_nat_pow(O*a,O*b){
 I x=N(a),e=N(b),r=1;
 while(e){if(e&1)r=mul(r,x);e>>=1;if(e)x=mul(x,x);}
 return pack(r,false);
}
#define CMP(t,f,op) bool lean_##t##_big_##f(O*a,O*b){return readnum(a,#t[0]=='i') op readnum(b,#t[0]=='i');}
CMP(int,eq,==) CMP(int,lt,<) CMP(int,le,<=)
CMP(nat,eq,==) CMP(nat,lt,<) CMP(nat,le,<=)
void lean_initialize_runtime_module(void){
 if(live==2)return; check(!live && footprint==0);live=1;
 O*p=lean_cstr_to_nat("18446744073709551616");check(N(p)==((I)1<<64));lean_dec(p);live=2;
}
extern O*initialize_Init_Prelude(uint8_t);
O*initialize_Init(uint8_t b){return initialize_Init_Prelude(b);}
// Additional arithmetic for RV64.dispatchByte, same closed range as above.
O *lean_nat_big_mul(O *a, O *b) { return pack(mul(N(a), N(b)), false); }
O *lean_nat_overflow_mul(size_t a, size_t b) { return pack(mul(a,b), false); }
uint32_t lean_uint32_of_big_nat(O *a) { return (uint32_t)N(a); }
