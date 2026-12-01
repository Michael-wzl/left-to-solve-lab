/* Replay the base-2 compositeness tests left by the Lean interval reduction. */
#include <gmp.h>
#include <stdbool.h>
#include <stdio.h>

/* Given (P_k, P_{k+1}), obtain P_{2k} and P_{2k+1} by doubling. */
static void pell_number(mpz_t result, unsigned int index) {
    mpz_t next, even, odd;
    mpz_inits(next, even, odd, NULL);
    mpz_set_ui(result, 0);
    mpz_set_ui(next, 1);

    unsigned int mask = 1;
    while (mask <= index / 2) {
        mask <<= 1;
    }
    for (; mask != 0; mask >>= 1) {
        mpz_sub(even, next, result);
        mpz_mul(even, even, result);
        mpz_mul_2exp(even, even, 1);

        mpz_mul(odd, next, next);
        mpz_addmul(odd, result, result);
        if ((index & mask) != 0) {
            mpz_set(result, odd);
            mpz_mul_2exp(next, odd, 1);
            mpz_add(next, next, even);
        } else {
            mpz_set(result, even);
            mpz_set(next, odd);
        }
    }
    mpz_clears(next, even, odd, NULL);
}

static bool fermat_witness(unsigned int index) {
    mpz_t n, exponent, base, residue;
    mpz_inits(n, exponent, base, residue, NULL);
    pell_number(n, index);
    mpz_sub_ui(exponent, n, 1);
    mpz_set_ui(base, 2);
    mpz_powm(residue, base, exponent, n);
    bool composite = mpz_cmp_ui(residue, 1) != 0;
    printf("%u %zu %lu %s\n", index, mpz_sizeinbase(n, 2),
           mpz_fdiv_ui(residue, 1000000007),
           composite ? "composite" : "inconclusive");
    fflush(stdout);
    mpz_clears(n, exponent, base, residue, NULL);
    return composite;
}

int main(void) {
    const unsigned int indices[] = {277097, 277547, 277787, 279119, 279551};
    bool all_composite = true;
    puts("Pell_index bit_length residue_mod_1000000007 verdict");
    for (size_t i = 0; i < sizeof(indices) / sizeof(indices[0]); ++i) {
        if (!fermat_witness(indices[i])) {
            all_composite = false;
        }
    }
    return all_composite ? 0 : 1;
}
