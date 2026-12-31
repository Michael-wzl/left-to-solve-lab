/* Look for local orders of w^n supported on primes <= limit, assuming (H).
   No factors of P_n or its exponent are inputs. */
#define main pell_lift_main
#include "pell_lift.c"
#undef main

static bool support(unsigned n, mpz_srcptr primorial) {
    mpz_t q, e, a, g, t, x, y;
    mpz_inits(q, e, a, g, t, x, y, NULL);
    pell(q, n);
    unsigned s = mpz_fdiv_ui(q, 8);
    if (s == 1) mpz_sub_ui(e, q, 1);
    else mpz_add_ui(e, q, 1);
    bool ok = (s == 1 || s == 5) && mpz_divisible_ui_p(e, 2*n);
    if (!ok) goto done;
    mpz_divexact_ui(e, e, 2*n);
    mpz_set_ui(a, 1);
    mpz_mod(t, primorial, e);
    /* The progressively stripped e always divides the starting e. */
    for (;;) {
        mpz_gcd(g, t, e);
        if (mpz_cmp_ui(g, 1) == 0) break;
        mpz_divexact(e, e, g);
        mpz_mul(a, a, g);
    }
    mpz_mul_ui(t, a, n);
    ok = power(x, y, t, q);
    if (!ok) goto done;
    mpz_sub_ui(g, x, 1);
    mpz_gcd(g, g, q);
    mpz_gcd(g, g, y);
    printf("%u %zu %lu %lu ", n, mpz_sizeinbase(a, 2), tag(x), tag(y));
    if (!mpz_cmp(g, q)) puts("Q");
    else gmp_printf("%Zd\n", g);
    fflush(stdout);
done:
    mpz_clears(q, e, a, g, t, x, y, NULL);
    return ok;
}

int main(void) {
    mpz_t primorial;
    mpz_init(primorial);
    mpz_primorial_ui(primorial, 32000000);
    unsigned n, count = 0;
    while (scanf("%u", &n) == 1) {
        if (n < 11 || n > 400001 || !prime_index(n)) return 2;
        if (!support(n, primorial)) return 1;
        ++count;
    }
    mpz_clear(primorial);
    return count && feof(stdin) && !ferror(stdin) ? 0 : 2;
}
