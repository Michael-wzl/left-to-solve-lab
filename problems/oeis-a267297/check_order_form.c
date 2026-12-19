/* Independent finite check for the small values of U*V in order-seven.md.
   Enumerate the smaller coordinate first. Reconstruct A_n by the integer
   recurrence, not by exponentiation in the quadratic ring. */
#include <stdint.h>
#include <stdio.h>

typedef __uint128_t wide;
enum { B = 2000000, L = 840, S = 3*5*11*13*19*29 };
static const wide M = (wide)8*S*31*41*71*113*281*337*3361;
static wide powers[L];
static unsigned char present[3][S];

static unsigned gcd(unsigned a, unsigned b) {
    while (b) { unsigned t = a % b; a = b; b = t; }
    return a;
}

static int check(unsigned n, wide A, uint64_t *rows) {
    /* side = 0 takes U <= V, side = 1 takes V < U. Find all offsets
       of the larger coordinate that give the required multiple of 49. */
    for (unsigned side = 0; side < 2; ++side) {
        for (unsigned x = 1; x*x <= B; ++x) {
            if (x % 7 == 0) continue;
            for (unsigned offset = side; offset < 49+side; ++offset) {
                unsigned y0 = x+offset;
                unsigned u = side ? y0 : x, v = side ? x : y0;
                if ((u*u + 2*(unsigned)(A%49)*u*v + 49*49 - v*v%49) % 49) continue;
                for (unsigned y = y0; y <= B/x; y += 49) {
                    u = side ? y : x;
                    v = side ? x : y;
                    unsigned r = 1+(u*v%2);
                    unsigned tag = (1ULL*u*u + 2ULL*(unsigned)(A%S)*u*v + S - 1ULL*v*v%S) % S;
                    ++*rows;
                    if (!present[r][tag] || gcd(x,y) != 1) continue;
                    wide f = ((wide)u*u + 2*A*u*v + M - (wide)v*v) % M;
                    for (unsigned i = 0; i < L; ++i) {
                        if (f != r*powers[i]%M) continue;
                        fprintf(stderr, "Survivor at n=%u U=%u V=%u a=%u\n",n,u,v,i);
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
}

int main(void) {
    wide A = 1, next = 1, z = 1;
    for (unsigned i = 0; i < L; ++i) {
        powers[i] = z;
        for (unsigned r = 1; r <= 2; ++r) present[r][r*z%S] = 1;
        z = 7*z%M;
    }
    if (z != 1) return 2;
    unsigned classes = 0;
    uint64_t rows = 0;
    for (unsigned n = 0; n < L; ++n) {
        /* The centre 2k of a genuine pair is 6 modulo 12. */
        if ((n%12 == 5 && gcd(n,L) == 1 && gcd(n+2,L) == 1) ||
            (n%12 == 7 && gcd(n,L) == 1 && gcd(n-2,L) == 1)) {
            ++classes;
            if (check(n, A, &rows)) return 1;
        }
        wide tmp = (A+2*next)%(49*M);
        A = next;
        next = tmp;
    }
    if (A != 1 || next != 1 || classes != 60) return 3;
    printf("%u classes, %llu orientations before coprimality, no survivor through %u.\n",
           classes,(unsigned long long)rows,B);
    return 0;
}
