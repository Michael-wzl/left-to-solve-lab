/* Integer arithmetic for check_twin_signs.py. Print the gcd at every
   exponent, including small gcds, so the caller can check the range. */
#include <gmp.h>
#include <stdio.h>
#include <string.h>

static int spectrum(void) {
    mpz_t a, b, g;
    mpz_inits(a, b, g, NULL);
    mpz_set_ui(a, 1);
    mpz_set_ui(b, 1);
    for (unsigned e = 1; e <= 100000; ++e) {
        mpz_mul_ui(a, a, 5);
        mpz_mul_si(b, b, -7);
        mpz_add_ui(a, a, 1);
        mpz_add_ui(b, b, 1);
        mpz_gcd(g, a, b);
        gmp_printf("side %u %Zd\n", e, g);
        mpz_sub_ui(a, a, 1);
        mpz_sub_ui(b, b, 1);
        if (e <= 20332 && e % 4 == 0) {
            mpz_sub_ui(a, a, 1);
            mpz_sub_ui(b, b, 1);
            mpz_gcd(g, a, b);
            gmp_printf("joint %u %Zd\n", e, g);
            mpz_add_ui(a, a, 1);
            mpz_add_ui(b, b, 1);
        }
        if (e % 1000 == 0) fflush(stdout);
    }
    mpz_clears(a, b, g, NULL);
    return ferror(stdout) ? 1 : 0;
}

/* For the indices supplied by the caller, compute 5^E modulo U.
   An ordinary recurrence supplies (A_k, P_k) and then P_(2k-1). */
static int direct(void) {
    mpz_t a, h, u, e, t, r;
    mpz_inits(a, h, u, e, t, r, NULL);
    unsigned k;
    while (scanf("%u", &k) == 1) {
        if (k < 9 || k > 30000 || k % 6 != 3) return 1;
        mpz_set_ui(a, 1);
        mpz_set_ui(h, 0);
        for (unsigned j = 0; j < 2*k-1; ++j) {
            mpz_add(t, a, h);
            mpz_add(a, t, h);
            mpz_set(h, t);
            if (j+1 == k) {
                mpz_mul(e, h, h);
                mpz_sub_ui(e, e, 1);
                mpz_mul(e, e, a);
                if (!mpz_divisible_ui_p(e, 4)) return 1;
                mpz_divexact_ui(e, e, 4);
            }
        }
        mpz_set(u, h);
        mpz_set_ui(r, 5);
        mpz_powm(r, r, e, u);
        if (k % 4 == 1) mpz_add_ui(r, r, 1);
        else mpz_sub_ui(r, r, 1);
        mpz_mod(r, r, u);
        if (!mpz_sgn(r)) return 1;
        printf("%u %lu\n", k, mpz_fdiv_ui(r, 1000000007));
        fflush(stdout);
    }
    mpz_clears(a, h, u, e, t, r, NULL);
    return feof(stdin) && !ferror(stdout) ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "spectrum")) return spectrum();
    if (argc == 2 && !strcmp(argv[1], "direct")) return direct();
    fprintf(stderr, "usage: %s spectrum|direct\n", argv[0]);
    return 2;
}
