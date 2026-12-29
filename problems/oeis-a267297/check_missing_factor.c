/* The two factors at 3. Input n h with 3h = predicted exponent mod n.
   Work in the quadratic coefficient algebra at the full Pell modulus. */
#define main pell_lift_main
#include "pell_lift.c"
#undef main

/* Build O, the part at the identity, and C, the part at Phi_3. */
static void parts(mpz_ptr o, mpz_ptr c, mpz_srcptr x, mpz_srcptr y, mpz_srcptr q) {
    mpz_sub_ui(o,x,1);
    mpz_gcd(o,o,q);
    mpz_gcd(o,o,y);
    mpz_mul_2exp(c,x,1);
    mpz_add_ui(c,c,1);
    mpz_gcd(c,c,q);
}

static bool norm_one(mpz_srcptr x, mpz_srcptr y, mpz_srcptr q) {
    mpz_t t;
    mpz_init(t);
    mpz_mul(t,x,x);
    mpz_submul(t,y,y);
    mpz_submul(t,y,y);
    mpz_sub_ui(t,t,1);
    bool ok=mpz_divisible_p(t,q);
    mpz_clear(t);
    return ok;
}

static void report(mpz_srcptr x, mpz_srcptr q) {
    if (mpz_cmp(x,q)==0) printf(" Q");
    else gmp_printf(" %Zd",x);
}

static bool thirds(unsigned n, unsigned h) {
    mpz_t q,t,x,y,u,v,a,b,j,k,m,r,tmp;
    mpz_inits(q,t,x,y,u,v,a,b,j,k,m,r,tmp,NULL);
    pell(q,n);
    unsigned s=mpz_fdiv_ui(q,8);
    if (s==1) mpz_sub_ui(t,q,1);
    else mpz_add_ui(t,q,1);
    bool ok=(s==1 || s==5) && mpz_divisible_ui_p(t,6*n) && !mpz_divisible_ui_p(t,18*n);
    if (!ok) goto done;
    mpz_divexact_ui(t,t,6*n);
    ok=power(x,y,t,q) && norm_one(x,y,q);
    if (!ok) goto done;
    /* (u,v) = w^(e/3) times delta^(-h). */
    pell(b,2*h);
    pell(a,2*h+1);
    mpz_sub(a,a,b);
    if (h&1) mpz_neg(a,a);
    else mpz_neg(b,b);
    mpz_mul(u,x,a);
    mpz_addmul(u,y,b);
    mpz_addmul(u,y,b);
    mpz_mod(u,u,q);
    mpz_mul(v,x,b);
    mpz_addmul(v,y,a);
    mpz_mod(v,v,q);
    ok=norm_one(u,v,q);
    if (!ok) goto done;
    parts(j,k,u,v,q);
    /* The n-th power of (u,v), by two-coordinate multiplication. */
    mpz_set_ui(a,1);
    mpz_set_ui(b,0);
    for (unsigned i=n; i; i>>=1) {
        if (i&1) {
            mpz_mul(tmp,a,u);
            mpz_addmul(tmp,b,v);
            mpz_addmul(tmp,b,v);
            mpz_mul(b,b,u);
            mpz_addmul(b,a,v);
            mpz_mod(a,tmp,q);
            mpz_mod(b,b,q);
        }
        mpz_mul(tmp,u,u);
        mpz_mul_2exp(tmp,tmp,1);
        mpz_sub_ui(tmp,tmp,1);
        mpz_mul(v,v,u);
        mpz_mul_2exp(v,v,1);
        mpz_mod(u,tmp,q);
        mpz_mod(v,v,q);
    }
    parts(m,r,a,b,q);
    ok=norm_one(a,b,q) && mpz_divisible_p(m,j) && mpz_divisible_p(r,k);
    if (ok) {
        printf("%u %u %zu %lu %lu %lu %lu",n,h,mpz_sizeinbase(q,2),tag(x),tag(y),tag(a),tag(b));
        report(j,q); report(k,q); report(m,q); report(r,q);
        putchar('\n');
        fflush(stdout);
    }
done:
    mpz_clears(q,t,x,y,u,v,a,b,j,k,m,r,tmp,NULL);
    return ok;
}

int main(void) {
    unsigned n,h,count=0;
    while (scanf("%u%u",&n,&h)==2) {
        if (n<11 || n>2000001 || !prime_index(n) || h>=n) return 2;
        if (!thirds(n,h)) return 1;
        ++count;
    }
    return count && feof(stdin) ? 0 : 2;
}
