/* Reuse the lab's exact Pell recurrence and full base-two residue comparison.
   Inputs are odd k in the remaining list. A failure at 2k-1 forces an extra
   norm solution. Output is a small tag, never used in the primality comparison. */
#define main interval_main
#include "fermat.c"
#undef main

int main(void) {
    unsigned k, count = 0;
    while (scanf("%u", &k) == 1) {
        if (k < 7 || k > 1000000 || k % 6 != 3) return 2;
        if (!fermat_witness(2*k-1)) return 1;
        ++count;
    }
    return count && feof(stdin) && !ferror(stdin) ? 0 : 2;
}
