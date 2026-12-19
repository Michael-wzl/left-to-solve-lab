/* Sieve q = m*n +/- 1 in increasing multiplier blocks.
   Reads k on stdin. A nonzero result is a proposed divisor. The proof
   checker separately verifies its size and divisibility. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef __uint128_t u128;

static u64 add(u64 a, u64 b, u64 q) {
    u64 s = a + b;
    return s >= q ? s - q : s;
}

/* Montgomery product. All moduli here are odd and below 2^63. */
static u64 mul(u64 a, u64 b, u64 q, u64 inv) {
    u128 z = (u128)a * b;
    u64 t = (u64)z * inv;
    u64 x = (u64)((z + (u128)t*q) >> 64);
    return x >= q ? x - q : x;
}

/* A_j + P_j sqrt(2) = (1 + sqrt(2))^j.
   Doubling uses A_2j = 2 A_j^2 - (-1)^j and P_2j = 2 A_j P_j. */
static int divides(unsigned n, u64 q) {
    u64 inv = 1;
    for (int i=0; i<6; ++i) inv *= 2 - q*inv;
    inv = -inv;
    u64 one = (-q) % q, a = one, p = 0;
    unsigned odd = 0;
    for (unsigned bit = 1u << (31 - __builtin_clz(n)); bit; bit >>= 1) {
        u64 v = mul(a,p,q,inv), w = mul(a,a,q,inv);
        p = add(v,v,q);
        a = add(add(w,w,q),odd ? one : q-one,q);
        odd = n & bit;
        if (odd) {
            u64 t = add(a,p,q);
            a = add(t,p,q);
            p = t;
        }
    }
    return p == 0;
}

enum { BLOCK = 32768, TRIAL = 4096 };
static unsigned primes[TRIAL], count;

static void init(void) {
    unsigned char composite[TRIAL] = {0};
    for (unsigned d=3; d<TRIAL; d+=2) {
        if (composite[d]) continue;
        primes[count++] = d;
        for (unsigned j=d*d; j<TRIAL; j+=2*d) composite[j]=1;
    }
}

struct series {
    unsigned n;
    u64 step, first;
    unsigned next[TRIAL];
};

/* q = step*i + first. Each sieve prime marks one class or none. */
static void setup(struct series *s, unsigned n, int split, unsigned start) {
    s->n = n;
    s->step = 8ull*n;
    unsigned m = split ? 8 : (6*n)%8;
    s->first = (u64)m*n + (split ? 1 : -1) + start*s->step;
    for (unsigned i=0; i<count; ++i) {
        unsigned p = primes[i], a = s->step%p;
        if (!a) { s->next[i] = UINT32_MAX; continue; }
        unsigned r = 1;
        for (unsigned e=p-2; e; e>>=1) {
            if (e&1) r = r*a%p;
            a = a*a%p;
        }
        s->next[i] = (p-s->first%p)*r%p;
    }
}

/* A nonzero list_k reports every hit for this k and continues the search.
   Small candidates must be tested even if marked by their own prime. */
static u64 search(struct series *s, unsigned width, unsigned list_k) {
    unsigned char marked[BLOCK];
    memset(marked,0,width);
    for (unsigned i=0; i<count; ++i) {
        unsigned j=s->next[i];
        if (j == UINT32_MAX) continue;
        for (; j<width; j+=primes[i]) marked[j]=1;
        s->next[i]=j-width;
    }
    u64 q = s->first;
    for (unsigned j=0; j<width; ++j, q+=s->step) {
        if (marked[j] && q>=TRIAL) continue;
        if (!divides(s->n,q)) continue;
        if (!list_k) return q;
        printf("%u %u %" PRIu64 "\n",list_k,s->n,q);
    }
    s->first = q;
    return 0;
}

int main(int argc, char **argv) {
    int all = argc == 4 && !strcmp(argv[3],"--all");
    if (argc != 3 && !all) return 2;
    unsigned long lo=strtoul(argv[1],NULL,10), hi=strtoul(argv[2],NULL,10);
    if ((!all && lo<1024) || lo%8 || hi%8 || hi<=lo || hi>(1ul<<32)) return 2;
    init();
    unsigned k;
    while (scanf("%u",&k)==1) {
        if (k<7 || k>1000000 || k%6!=3) return 2;
        struct series forms[4];
        for (int j=0; j<4; ++j) setup(&forms[j],2*k-1+2*(j/2),j%2,lo/8);
        unsigned n=0;
        u64 q=0;
        for (unsigned i=lo/8; i<hi/8 && !q; ) {
            unsigned width=hi/8-i;
            if (width>BLOCK) width=BLOCK;
            for (int j=0; j<4; ++j) {
                q=search(&forms[j],width,all ? k : 0);
                if (q) { n=forms[j].n; break; }
            }
            i+=width;
        }
        if (!all) printf("%u %u %" PRIu64 "\n",k,n,q);
        fflush(stdout);
    }
    return ferror(stdin) || ferror(stdout);
}
