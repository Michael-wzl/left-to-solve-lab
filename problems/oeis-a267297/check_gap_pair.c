/* For each line compare two prescribed residues to the SAME Pell power
   (-3-2 sqrt(2))^j, 0 <= j < n. The companion Python checker supplies
   and validates the two moduli and residues. No exponent is returned. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

typedef struct {
    uint64_t z, x, y;
} residue;

static bool valid(residue a) {
    return a.z >= 3 && a.z < (UINT64_C(1) << 60) && a.x < a.z && a.y < a.z;
}

/* A_j is the scalar coefficient. A_(j+1) = -3 A_j - 4 B_j,
   so successive A's also test B_j, since z is odd. */
static bool common(unsigned n, residue a, residue b) {
    uint64_t u = 1, v = a.z - 3, x = 1, y = b.z - 3;
    const uint64_t av = (7*a.z - 3*a.x - 4*a.y) % a.z;
    const uint64_t by = (7*b.z - 3*b.x - 4*b.y) % b.z;
    for (unsigned j = 0; j < n; j++) {
        if (u == a.x && x == b.x && v == av && y == by) return true;
        uint64_t next = (7*a.z - 6*v - u) % a.z;
        u = v;
        v = next;
        next = (7*b.z - 6*y - x) % b.z;
        x = y;
        y = next;
    }
    return false;
}

int main(void) {
    unsigned n;
    residue a, b;
    int rc;
    const char *format = "%u %" SCNu64 " %" SCNu64 " %" SCNu64
                         " %" SCNu64 " %" SCNu64 " %" SCNu64;
    while ((rc = scanf(format, &n, &a.z, &a.x, &a.y, &b.z, &b.x, &b.y)) == 7) {
        if (n > 2000001 || n < 3 || !valid(a) || !valid(b) ||
            !(a.z & 1) || !(b.z & 1)) return 2;
        printf("%u %s\n", n, common(n, a, b) ? "common" : "different");
    }
    return rc == EOF && !ferror(stdin) && !ferror(stdout) ? 0 : 2;
}
