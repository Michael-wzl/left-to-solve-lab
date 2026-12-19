/* Independent GMP replay of the first four indices in the December 15 list.
   Compute the full residues. Only their small fingerprints are printed. */
#include <gmp.h>
#include <stdbool.h>
#include <stdio.h>

static unsigned long label(mpz_srcptr x) {
    return mpz_fdiv_ui(x, 1000000007);
}

/* Check the two cross powers and compare with a separate Fermat test. */
static bool cross(mpz_srcptr q, mpz_srcptr other) {
    mpz_t e, z, t, f;
    mpz_inits(e, z, t, f, NULL);
    mpz_fdiv_q_ui(e, q, 4);
    mpz_powm(z, other, e, q);
    mpz_powm_ui(t, z, 4, q);
    mpz_set_ui(f, 2);
    mpz_sub_ui(e, q, 1);
    mpz_powm(f, f, e, q);
    printf(" %lu", label(z));
    fflush(stdout);
    bool ok = mpz_cmp_ui(z, 1) != 0 && mpz_cmp(t, f) == 0 && mpz_cmp_ui(f, 1) != 0;
    mpz_clears(e, z, t, f, NULL);
    return ok;
}

static bool verify(unsigned k) {
    if (k % 30 != 9 && k % 30 != 21) return false;
    mpz_t a, h, u, v, s, w, d, e, root, t, b;
    mpz_inits(a, h, u, v, s, w, d, e, root, t, b, NULL);
    /* Ordinary recurrence, independent of the Lean binary powering tree. */
    mpz_set_ui(a, 1);
    for (unsigned j = 0; j < k; ++j) {
        mpz_add(t, a, h);
        mpz_add(a, t, h);
        mpz_set(h, t);
    }
    mpz_mul(s, a, a);
    mpz_addmul(s, h, h);
    mpz_addmul(s, h, h);
    mpz_mul(w, a, h);
    mpz_mul_ui(w, w, 2);
    mpz_sub(u, s, w);
    mpz_add(v, s, w);
    mpz_mul(d, u, v);
    mpz_mul(t, w, w);
    mpz_add_ui(t, t, 1);
    bool ok = mpz_cmp(t, d) == 0 && mpz_cmp_ui(u, 1) > 0;
    mpz_mul(e, h, h);
    mpz_sub_ui(e, e, 1);
    mpz_mul(e, e, a);
    if (!mpz_divisible_ui_p(e, 4)) ok = false;
    mpz_fdiv_q_ui(e, e, 4);
    mpz_mul(root, s, w);
    if (k % 4 == 3) mpz_neg(root, root);
    mpz_mod(root, root, d);
    mpz_powm_ui(t, root, 2, d);
    mpz_sub_ui(b, d, 1);
    ok = ok && mpz_cmp_ui(t, 1) == 0 && mpz_cmp_ui(root, 1) && mpz_cmp(root, b);
    /* Check the orientation independently of the Pell formula for the root. */
    mpz_srcptr minus = k % 4 == 1 ? u : v;
    mpz_srcptr plus = k % 4 == 1 ? v : u;
    mpz_add_ui(t, root, 1);
    mpz_sub_ui(b, root, 1);
    ok = ok && mpz_divisible_p(t, minus) && mpz_divisible_p(b, plus);
    printf("%u %lu", k, label(root));
    const unsigned bases[] = {5, 7, 31 * 31};
    for (unsigned j = 0; j < 3; ++j) {
        mpz_set_ui(b, bases[j]);
        mpz_powm(t, b, e, d);
        printf(" %lu", label(t));
        fflush(stdout);
        if (mpz_cmp(t, root) == 0) ok = false;
    }
    if (!cross(u, v) || !cross(v, u)) ok = false;
    puts(ok ? " verified" : " mismatch");
    mpz_clears(a, h, u, v, s, w, d, e, root, t, b, NULL);
    return ok;
}

int main(void) {
    const unsigned cases[] = {10449, 10491, 10659, 10689};
    puts("k root 5^E 7^E 31^(2E) lower_cross upper_cross (residues reduced mod 1000000007)");
    for (unsigned i = 0; i < sizeof cases / sizeof cases[0]; ++i)
        if (!verify(cases[i])) return 1;
    return 0;
}
