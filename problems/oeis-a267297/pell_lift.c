/* Evaluate the integer Pell lift at (11+6 sqrt(2))/7 by traces.
   No trial divisors or factors are inputs. GMP with 64-bit unsigned long. */
#include <gmp.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>

/* Compute A_n and P_n together by binary powering. */
static void pell(mpz_t p, unsigned n) {
    mpz_t a, t;
    mpz_inits(a, t, NULL);
    mpz_set_ui(a, 1);
    mpz_set_ui(p, 0);
    unsigned mask = 1;
    while (mask <= n/2) mask <<= 1;
    for (; mask; mask >>= 1) {
        mpz_mul(t, a, p);
        mpz_mul(a, a, a);
        mpz_addmul(a, p, p);
        mpz_addmul(a, p, p);
        mpz_mul_2exp(p, t, 1);
        if (n & mask) {
            mpz_add(t, a, p);
            mpz_add(a, t, p);
            mpz_set(p, t);
        }
    }
    mpz_clears(a, t, NULL);
}

/* For w=(11+6 sqrt(2))/7, keep c_j and c_(j+1), where
   c_j=(w^j + w^(-j))/2. The final coefficient of sqrt(2) follows
   from 7 c_(j+1)=11 c_j+12 y_j. */
static bool power(mpz_t x, mpz_t y, mpz_srcptr e, mpz_srcptr q) {
    mpz_t c, next, mid, inv;
    mpz_inits(c, next, mid, inv, NULL);
    mpz_set_ui(c, 7);
    if (!mpz_invert(c, c, q)) return false;
    mpz_mul_ui(c, c, 11);
    mpz_mod(c, c, q);
    mpz_set_ui(x, 1);
    mpz_set(next, c);
    for (size_t j = mpz_sizeinbase(e, 2); j; --j) {
        mpz_mul(mid, x, next);
        mpz_mul_2exp(mid, mid, 1);
        mpz_sub(mid, mid, c);
        mpz_mod(mid, mid, q);
        bool bit = mpz_tstbit(e, j-1);
        mpz_ptr even = bit ? next : x;
        mpz_mul(even, even, even);
        mpz_mul_2exp(even, even, 1);
        mpz_sub_ui(even, even, 1);
        mpz_mod(even, even, q);
        mpz_set(bit ? x : next, mid);
    }
    mpz_set_ui(inv, 12);
    if (!mpz_invert(inv, inv, q)) return false;
    mpz_mul_ui(y, next, 7);
    mpz_submul_ui(y, x, 11);
    mpz_mul(y, y, inv);
    mpz_mod(y, y, q);
    mpz_clears(c, next, mid, inv, NULL);
    return true;
}

static unsigned long tag(mpz_srcptr v) {
    return mpz_fdiv_ui(v, 1000000007UL);
}

/* Compare both coordinates with delta^j, where delta=-(1+sqrt(2))^2.
   Use A_b=P_(b+1)-P_b. Neither the equality nor the lift verdict uses tags. */
static bool matches(unsigned j, mpz_srcptr q, mpz_srcptr x, mpz_srcptr y) {
    mpz_t a, b;
    mpz_inits(a, b, NULL);
    pell(b, 2*j);
    pell(a, 2*j+1);
    mpz_sub(a, a, b);
    if (j & 1) {
        mpz_neg(a, a);
        mpz_neg(b, b);
    }
    bool ok = mpz_congruent_p(x, a, q) && mpz_congruent_p(y, b, q);
    mpz_clears(a, b, NULL);
    return ok;
}

static bool evaluate(unsigned n, bool expect_lift, unsigned j) {
    mpz_t q, e, x, y, diff;
    mpz_inits(q, e, x, y, diff, NULL);
    pell(q, n);
    if (mpz_fdiv_ui(q, 8) == 1) mpz_sub_ui(e, q, 1);
    else if (mpz_fdiv_ui(q, 8) == 5) mpz_add_ui(e, q, 1);
    else return false;
    if (!mpz_divisible_ui_p(e, 2*n)) return false;
    mpz_divexact_ui(e, e, 2*n);
    if (!power(x, y, e, q)) return false;
    if (mpz_even_p(x)) mpz_sub(x, x, q);
    if (mpz_odd_p(y)) mpz_sub(y, y, q);
    mpz_mul(diff, x, x);
    mpz_submul(diff, y, y);
    mpz_submul(diff, y, y);
    mpz_sub_ui(diff, diff, 1);
    if (!mpz_divisible_p(diff, q)) return false;
    mpz_divexact(diff, diff, q);
    bool lifted = mpz_sgn(diff) == 0;
    printf("%u %zu %lu %lu %lu %s", n, mpz_sizeinbase(q, 2), tag(x),
           tag(y), tag(diff), lifted ? "lift" : "failure");
    if (j < n) printf(" %u %s", j, matches(j, q, x, y) ? "match" : "mismatch");
    putchar('\n');
    fflush(stdout);
    mpz_clears(q, e, x, y, diff, NULL);
    return lifted == expect_lift;
}

static bool check(unsigned n, bool expect_lift) {
    return evaluate(n, expect_lift, n);
}

static bool prime_index(unsigned n) {
    for (unsigned i = 2; i <= n/i; ++i)
        if (n % i == 0) return false;
    return n > 1;
}

/* Test just the half power, including the full congruence in both
   coordinates. The two tags are diagnostics after the decision. */
static bool half_power(unsigned n) {
    mpz_t q, t, x, y, norm;
    mpz_inits(q, t, x, y, norm, NULL);
    pell(q, n);
    unsigned long r = mpz_fdiv_ui(q, 8);
    bool ok = r == 1 || r == 5;
    if (r == 1) mpz_sub_ui(t, q, 1);
    else mpz_add_ui(t, q, 1);
    mpz_fdiv_q_2exp(t, t, 1);
    ok = ok && mpz_divisible_ui_p(t, n) && power(x, y, t, q);
    mpz_mul(norm, x, x);
    mpz_submul(norm, y, y);
    mpz_submul(norm, y, y);
    mpz_sub_ui(norm, norm, 1);
    ok = ok && mpz_divisible_p(norm, q);
    if (ok) {
        bool pass = mpz_cmp_ui(x, 1) == 0 && mpz_sgn(y) == 0;
        printf("%u %zu %lu %lu %s\n", n, mpz_sizeinbase(q, 2),
               tag(x), tag(y), pass ? "pass" : "failure");
        fflush(stdout);
    }
    mpz_clears(q, t, x, y, norm, NULL);
    return ok;
}

/* Observed passes from a separate calculation using both coordinates.
   This is a check on a fixed input, not a list of primality certificates. */
static bool check_twins(void) {
    const unsigned pass[] = {29,41,101,523,1301,13339,28183};
    const size_t count = sizeof pass / sizeof *pass;
    unsigned pairs = 0;
    size_t j = 0;
    for (unsigned k = 7; k <= 15000; k += 2) {
        if (!prime_index(2*k-1) || !prime_index(2*k+1)) continue;
        size_t before = j;
        for (unsigned n = 2*k-1; n <= 2*k+1; n += 2) {
            bool expect = j < count && pass[j] == n;
            if (!check(n, expect)) return false;
            if (expect) ++j;
        }
        if (j - before == 2) return false;
        ++pairs;
    }
    return pairs == 237 && j == count;
}

/* Prove that w^(2na) != 1 for 1 <= a <= 2*L^2 + L.
   T_i = w^(2ni) + w^(-2ni) is scalar. A period a in that interval
   forces T_0 = T_a for a <= L, or T_(2Lj) = T_i with 1 <= j <= L
   and 0 <= i <= L, by reflecting around the nearest multiple of 2L.
   Comparing low words of canonical residues suffices for INEQUALITY.
   Any collision is inconclusive. */
static bool trace_separation(unsigned n, unsigned L) {
    if (L == 0 || L > 1024) return false;
    mpz_t q, t, prev, cur, next, step;
    mpz_inits(q, t, prev, cur, next, step, NULL);
    pell(q, n);
    mpz_set_ui(t, 2*n);
    bool ok = power(cur, next, t, q);
    if (!ok) goto done;
    mpz_mul_2exp(cur, cur, 1);
    mpz_mod(cur, cur, q);
    mpz_set(step, cur);
    mpz_set_ui(prev, 2);
    unsigned long small[1025];
    small[0] = 2;
    for (unsigned i = 1; i <= L; ++i) {
        small[i] = mpz_get_ui(cur);
        if (small[i] == small[0]) { ok = false; goto done; }
        if (i < L) {
            mpz_mul(next, step, cur);
            mpz_sub(next, next, prev);
            mpz_mod(next, next, q);
            mpz_swap(prev, cur);
            mpz_swap(cur, next);
        }
    }
    /* T_(2L) = T_L^2 - 2. The same recurrence now steps by 2L. */
    mpz_mul(step, cur, cur);
    mpz_sub_ui(step, step, 2);
    mpz_mod(step, step, q);
    mpz_set_ui(prev, 2);
    mpz_set(cur, step);
    for (unsigned j = 1; j <= L; ++j) {
        unsigned long word = mpz_get_ui(cur);
        for (unsigned i = 0; i <= L; ++i)
            if (word == small[i]) { ok = false; goto done; }
        if (j < L) {
            mpz_mul(next, step, cur);
            mpz_sub(next, next, prev);
            mpz_mod(next, next, q);
            mpz_swap(prev, cur);
            mpz_swap(cur, next);
        }
    }
done:
    mpz_clears(q, t, prev, cur, next, step, NULL);
    return ok;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--period")) {
        /* Positive controls. At 17 and 19 the squared powers return
           at 122 and 2356. Neither control uses a factor of the modulus. */
        if (trace_separation(17, 8) || trace_separation(19, 35)) return 1;
        unsigned n;
        int count = 0;
        while (scanf("%u", &n) == 1) {
            if (n < 17 || n > 2000001 || !prime_index(n)) return 2;
            unsigned L = 1;
            while (2*L*L + L < n) ++L;
            bool ok = trace_separation(n, L);
            printf("%u %u %s\n", n, L, ok ? "separated" : "inconclusive");
            fflush(stdout);
            if (!ok) return 1;
            ++count;
        }
        return count && feof(stdin) && !ferror(stdin) ? 0 : 2;
    }
    if (argc == 2 && !strcmp(argv[1], "--half")) {
        unsigned n;
        int count = 0;
        while (scanf("%u", &n) == 1) {
            if (n < 5 || n > 2000001 || !prime_index(n)) return 2;
            if (!half_power(n)) return 1;
            ++count;
        }
        return count && feof(stdin) && !ferror(stdin) ? 0 : 2;
    }
    /* The Python verifier supplies the norm-7 predictions for fixed examples. */
    if (argc == 2 && !strcmp(argv[1], "--targets")) {
        unsigned n, j, expected;
        int count = 0;
        while (scanf("%u %u %u", &n, &j, &expected) == 3) {
            if (n < 5 || n > 2000001 || j >= n || expected > 1 || !prime_index(n)) return 2;
            if (!evaluate(n, expected != 0, j)) return 1;
            ++count;
        }
        return count && feof(stdin) && !ferror(stdin) ? 0 : 2;
    }
    const unsigned controls[] = {5,11,13,29,41,89,101,1361};
    const unsigned short_cases[] = {7,17,19,2081};
    const unsigned large[] = {62129,62131,62297,66749,67577,72089,72101};
    bool twins = argc == 2 && !strcmp(argv[1], "--twins");
    if (argc > 2 || (argc == 2 && !twins && strcmp(argv[1], "--full"))) return 2;
    puts("n bits X_mod Y_mod quotient_mod verdict");
    if (twins) return check_twins() ? 0 : 1;
    for (size_t i = 0; i < sizeof controls / sizeof *controls; ++i)
        if (!check(controls[i], true)) return 1;
    for (size_t i = 0; i < sizeof short_cases / sizeof *short_cases; ++i)
        if (!check(short_cases[i], false)) return 1;
    if (argc == 2)
        for (size_t i = 0; i < sizeof large / sizeof *large; ++i)
            if (!check(large[i], false)) return 1;
    return 0;
}
