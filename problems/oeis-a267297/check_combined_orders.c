/* Smooth part of e supplied independently by the rank sieve.
   Evaluate w^(nA) in both coordinates and compare w^A with delta^h
   on every factor where the n-th power is one. */
#define main pell_lift_main
#include "pell_lift.c"
#undef main

/* Check the entire 2,000,000-smooth part without using any Pell ranks. */
static bool smooth(mpz_srcptr primes, mpz_srcptr qdiff, mpz_srcptr divisor, mpz_srcptr a) {
    if (!mpz_divisible_p(qdiff,divisor)) return false;
    mpz_t u, v;
    mpz_inits(u,v,NULL);
    mpz_divexact(u,qdiff,divisor);
    mpz_gcd(v,u,primes);
    bool ok = mpz_cmp_ui(v,1)==0;
    mpz_set(u,a);
    while (ok && mpz_cmp_ui(u,1)>0) {
        mpz_gcd(v,u,primes);
        ok=mpz_cmp_ui(v,1)>0;
        if (ok) mpz_divexact(u,u,v);
    }
    mpz_clears(u,v,NULL);
    return ok;
}

static bool probe(unsigned n, mpz_srcptr a, unsigned h, mpz_srcptr primes) {
    mpz_t q, t, x, y, g, u, v, agree;
    mpz_inits(q,t,x,y,g,u,v,agree,NULL);
    pell(q,n);
    unsigned res = mpz_fdiv_ui(q,8);
    mpz_mul_ui(t,a,n);
    if (res==1) mpz_sub_ui(u,q,1);
    else mpz_add_ui(u,q,1);
    mpz_mul_2exp(v,t,1);
    bool ok=(res==1 || res==5) && smooth(primes,u,v,a) && power(x,y,t,q);
    if (!ok) {
        mpz_clears(q,t,x,y,g,u,v,agree,NULL);
        return false;
    }
    mpz_sub_ui(u,x,1);
    mpz_gcd(g,u,q);
    mpz_gcd(g,g,y);
    unsigned long tag_x=tag(x),tag_y=tag(y);
    mpz_set_ui(agree,1);
    if (ok && mpz_cmp_ui(g,1)>0) {
        ok=power(x,y,a,g);
        /* delta^h = (-1)^h alpha^(2h). */
        unsigned b = 2*h;
        bool negative = h%2;
        pell(u,b+1);
        pell(v,b);
        mpz_sub(u,u,v);
        if (negative) {mpz_neg(u,u); mpz_neg(v,v);}
        mpz_sub(u,x,u);
        mpz_sub(v,y,v);
        mpz_gcd(agree,g,u);
        mpz_gcd(agree,agree,v);
    }
    if (ok) {
        printf("%u %zu %lu %lu ",n,mpz_sizeinbase(a,2),tag_x,tag_y);
        if (mpz_cmp(g,q)==0) printf("Q ");
        else gmp_printf("%Zd ",g);
        if (mpz_cmp(agree,q)==0) puts("Q");
        else gmp_printf("%Zd\n",agree);
        fflush(stdout);
    }
    mpz_clears(q,t,x,y,g,u,v,agree,NULL);
    return ok;
}

int main(void) {
    unsigned n,h,count=0;
    mpz_t a,primes;
    mpz_inits(a,primes,NULL);
    mpz_primorial_ui(primes,2000000);
    while (gmp_scanf("%u %Zd %u",&n,a,&h)==3) {
        if (n<5 || n==7 || n>2000001 || !prime_index(n) || h>=n || mpz_sgn(a)<=0) return 2;
        if (!probe(n,a,h,primes)) return 1;
        ++count;
    }
    mpz_clears(a,primes,NULL);
    return count && feof(stdin) ? 0 : 2;
}
