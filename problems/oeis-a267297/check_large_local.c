/* Full-modulus certificates for fixed Pell indices. Build exactly as pell_lift.c.
   All gcd comparisons are made before printing the small diagnostic residues. */
#define main pell_lift_main
#include "pell_lift.c"
#undef main

/* For every prime dividing P_n, test that w^(2na) is different from 1 for
   1 <= a <= n. Multiples in (n/2,n] suffice. The scalar part of w^(2na)
   equals 1 exactly at the identity since the norm is 1, including split primes. */
static bool all_large(unsigned n) {
    mpz_t q, t, step, prev, cur, tmp, prod;
    mpz_inits(q,t,step,prev,cur,tmp,prod,NULL);
    pell(q,n);
    const unsigned first = n/2+1;
    mpz_set_ui(t,2*n);
    bool ok = power(step,tmp,t,q);
    mpz_mul_2exp(step,step,1);
    mpz_mul_ui(t,t,first-1);
    ok = ok && power(prev,tmp,t,q);
    mpz_add_ui(t,t,2*n);
    ok = ok && power(cur,tmp,t,q);
    mpz_set_ui(prod,1);
    for (unsigned a=first; ok && a<=n; ++a) {
        mpz_sub_ui(tmp,cur,1);
        mpz_mul(prod,prod,tmp);
        mpz_mod(prod,prod,q);
        if (a<n) {
            mpz_mul(tmp,step,cur);
            mpz_sub(tmp,tmp,prev);
            mpz_mod(tmp,tmp,q);
            mpz_swap(prev,cur);
            mpz_swap(cur,tmp);
        }
    }
    mpz_gcd(t,q,prod);
    if (ok) printf("%u %zu %lu %lu %s\n",n,mpz_sizeinbase(q,2),tag(cur),tag(prod),
                   mpz_cmp_ui(t,1)==0 ? "all-long" : "short-present");
    mpz_clears(q,t,step,prev,cur,tmp,prod,NULL);
    return ok;
}

/* The scalar part at (Q-epsilon)/2 detects each local half-power pass. */
static bool all_halves(unsigned n) {
    mpz_t q,e,x,y,t;
    mpz_inits(q,e,x,y,t,NULL);
    pell(q,n);
    unsigned r = mpz_fdiv_ui(q,8);
    if (r==1) mpz_sub_ui(e,q,1);
    else mpz_add_ui(e,q,1);
    mpz_fdiv_q_2exp(e,e,1);
    bool ok = (r==1 || r==5) && mpz_divisible_ui_p(e,n) && power(x,y,e,q);
    mpz_mul(t,x,x);
    mpz_submul(t,y,y);
    mpz_submul(t,y,y);
    mpz_sub_ui(t,t,1);
    ok = ok && mpz_divisible_p(t,q);
    mpz_sub_ui(t,x,1);
    mpz_gcd(t,q,t);
    if (ok) printf("%u %zu %lu %lu %s\n",n,mpz_sizeinbase(q,2),tag(x),tag(y),
                   mpz_cmp_ui(t,1)==0 ? "none-pass" :
                   (mpz_cmp_ui(x,1)==0 && mpz_sgn(y)==0 ? "full-pass" : "partial"));
    mpz_clears(q,e,x,y,t,NULL);
    return ok;
}

int main(int argc, char **argv) {
    if (argc!=2 || (strcmp(argv[1],"--large") && strcmp(argv[1],"--half"))) return 2;
    unsigned n,count=0;
    while (scanf("%u",&n)==1) {
        if (n<5 || n==7 || n>2000001 || !prime_index(n)) return 2;
        if (!(strcmp(argv[1],"--large")==0 ? all_large(n) : all_halves(n))) return 1;
        fflush(stdout);
        ++count;
    }
    return count && feof(stdin) && !ferror(stdin) ? 0 : 2;
}
