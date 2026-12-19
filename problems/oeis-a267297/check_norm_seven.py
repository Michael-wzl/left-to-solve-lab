#!/usr/bin/env python3
"""Verify the norm-7 prediction, the local comparisons and the new large examples."""
import argparse
from collections import Counter
from functools import lru_cache
from math import prod
from pathlib import Path
import subprocess

from check_coverage import build_rows
from check_pell_lift import ONE, exponent, lift, pell, pell_mod, power, prime, ratio, require
from check_rank_obstruction import all_k, indices, local

HERE = Path(__file__).resolve().parent
DELTA = (-3, -2)
LARGE_K = [37191, 37605, 37695, 38271, 39951, 40389, 41109, 41235, 41265, 41445, 41781, 42261]
ROUGH = [37605, 38271, 40389, 41235, 41445, 41781, 42261]
PASS = [5, 11, 13, 29, 41, 53, 59, 89, 97, 101, 167, 181, 191, 523, 929, 1217, 1301, 1361]
# Small signed-character controls. Each pair is a prime and its predicted
# local exponent c_z, checked by exponentiation in the coefficient algebra.
FACTORS = {
    5: [(29, 0)], 13: [(33461, 6)], 17: [(137, 5), (8297, 6)],
    19: [(37, 12), (179057, 6)], 23: [(229, 18), (982789, 8)],
    29: [(44560482149, 11)], 31: [(61, 16), (1301, 11), (3272609, 18)],
    37: [(593, 29), (78737, 25), (1101341, 26)],
    41: [(1746860020068409, 15)], 43: [(11437, 13), (890220016097, 28)],
    47: [(3761, 46), (91962100830401, 38)],
}


def epsilon(n):
    return 1 if n % 8 in (1, 7) else -1


def quotient(n, a, d):
    """Coefficients of ((a+sqrt(d))^(n^2-1)-1)/n modulo n."""
    modulus = n*n
    x, y = 1, 0
    for bit in bin(modulus-1)[2:]:
        x, y = (x*x+d*y*y) % modulus, 2*x*y % modulus
        if bit == "1":
            x, y = (a*x+d*y) % modulus, (x+a*y) % modulus
    require(x % n == 1 and y % n == 0, (a, d, n))
    return (x-1)//n, y//n


def via_frobenius(n, a, d):
    """Independent check using the n-th power and a trace recurrence."""
    mod = n*n
    # B_j = coefficient of sqrt(d), so A_j=B_(j+1)-a B_j.
    def two(j):
        if not j:
            return 0, 1
        b, c = two(j//2)
        even, odd = 2*b*(c-a*b) % mod, (c*c-7*b*b) % mod
        return (odd, (2*a*odd-7*even) % mod) if j % 2 else (even, odd)
    b, c = two(n)
    sign = 1 if pow(d, (n-1)//2, n) == 1 else -1
    u, v = (c-a*b-a) % mod, (sign*b-1) % mod
    require(u % n == v % n == 0, (n, d, "Frobenius"))
    # ((a+sqrt(d))^(n^2)-a-sqrt(d))/n divided by a+sqrt(d)
    u, v = u//n, v//n
    return (a*u-d*v)*pow(7, -1, n) % n, (a*v-u)*pow(7, -1, n) % n


@lru_cache(maxsize=None)
def predict(n):
    require(n >= 5 and n != 7, n)
    x, y = quotient(n, 3, 2)
    u, v = quotient(n, 2, -3)
    require((x, y) == via_frobenius(n, 3, 2), (n, "real field"))
    require((u, v) == via_frobenius(n, 2, -3), (n, "imaginary field"))
    require(x == u, (n, "norm"))
    c = (y-3*v) % n
    j = epsilon(n)*c*pow(2, -1, n) % n
    # e modulo n, without building P_n
    e, rem = divmod((pell_mod(n, 2*n*n)[1]-epsilon(n)) % (2*n*n), 2*n)
    require(not rem, (n, "Pell exponent"))
    return c, j, e


def controls():
    for n, entries in FACTORS.items():
        q = pell(n)[1]
        require(prime(n) and prod(z for z, _ in entries) == q, n)
        total = 0
        for z, cz in entries:
            # This also certifies primality by trial division in the only
            # two possible classes of prime factors of P_n.
            require(local(n, z) is not None, (n, z))
            require(power(DELTA, n, z) == ONE and DELTA[1] % z, (n, z))
            require(power(ratio(3, 1, z), exponent(z)//n, z) ==
                    power(DELTA, cz, z), (n, z, cz))
            total += epsilon(z)*cz
        require(total % n == predict(n)[0], (n, total))
    for n in PASS + [17, 19, 23, 31, 37, 43, 47, 103]:
        require(prime(n), n)
        c, j, e0 = predict(n)
        q = pell(n)[1]
        e = exponent(q)//(2*n)
        actual = power(ratio(3, 1, q), e, q)
        require(q % 7 == 1 and e % n == e0, (n, e0))
        require((actual == power(DELTA, j, q)) == (n in PASS), (n, c, j))
        require((lift(actual, q)[2] == 0) == (n in PASS), n)
    require(predict(13) == (7, 3, 0) and predict(31) == (22, 11, 0), "singular")
    # At 31, the short test cannot use the extra identity alternative.
    require(power(ratio(3, 1, 3272609), 4188992304, 3272609) != ONE, 31)
    print("Signed sum checked on 11 factorizations. Full powers agree on 18 passes and 8 failures.")


def indices_check():
    ks = all_k()
    require(len(ks) == 7369, len(ks))
    exceptions = []
    for k in sorted(ks):
        for n in indices(k):
            c, j, e0 = predict(n)
            if not c or not e0:
                exceptions.append((k, n, c, e0))
    require(exceptions == [(15, 31, 22, 0)], exceptions)
    left = list(map(int, (HERE/"remaining-k.txt").read_text().split()))
    require(left[38:50] == LARGE_K and left[50] == 42429 and len(left[50:]) == 1588, left[38:51])
    require(set(LARGE_K).issubset(ks), LARGE_K)
    print("14,738 indices checked. All C nonzero. The only n dividing e is 31.")
    return ks


def phase_mismatch(n, z):
    """Test (3) at a prime z previously certified to divide P_n."""
    c, _, e0 = predict(n)
    m, rem = divmod(exponent(z), 2*n)
    require(not rem, (n, z))
    return power(ratio(3, 1, z), 2*m*e0, z) != power(DELTA, epsilon(n)*c*m % n, z)


def coverage(ks):
    """Take one stored witness per k, then identify all remaining full powers."""
    rows = build_rows()
    require(set(rows) == ks, "twin enumeration")
    left = []
    for k, (n, z) in rows.items():
        if not z:
            left.append(k)
            continue
        require(n in indices(k) and local(n, z) is not None, (n, z))
        require(phase_mismatch(n, z), (n, z))
        if predict(n)[2] == 0:
            # The mismatch alone forces 31 | r_31, which does not exclude
            # a short pass at 31. Check its full lift separately.
            require(n == 31 and k == 15, (k, n))
            q = pell(31)[1]
            require(lift(power(ratio(3, 1, q), 4188992304, q), q)[2] != 0, n)
    require(len(rows)-len(left) == 5703, "stored witnesses")
    require(left[78:] == list(map(int, (HERE/"remaining-k.txt").read_text().split()))[50:],
            "residual list")
    require(left[66:78] == LARGE_K and sum(k < 42429 for k in ks) == 523, "cutoff")
    print("5,703 witnessed pairs checked, including the separate full power at 31.")
    return [2*k-1 for k in left[:78]]


def compare(rows, ks):
    seen, touched = set(), set()
    counts = Counter()
    for row in rows:
        k, n, z = map(int, row.split())
        require(k in ks and n in indices(k) and (n, z) not in seen, row)
        seen.add((n, z))
        r = local(n, z)
        if r is None:
            continue
        touched.add(k)
        _, j, e0 = predict(n)
        m, rem = divmod(exponent(z), 2*n)
        require(not rem and 1 <= m <= 2**22, row)
        mod = 2*n*exponent(z)
        e, rem = divmod((pell_mod(n, mod)[1]-epsilon(n)) % mod, 2*n)
        require(not rem and e % n == e0, row)
        w = ratio(3, 1, z)
        # A necessary relation for the exact prediction, using only e mod n.
        require(phase_mismatch(n, z), row)
        actual = power(w, e, z)
        require(actual != power(DELTA, j, z), row)
        require((power(actual, 2*n, z) == ONE) == (e % r == 0), row)
        counts["total"] += 1
        counts["ordinary"] += e0 != 0
        if e % r == 0:
            counts["old_pass"] += 1
            if power(actual, n, z) != ONE:
                counts["sign"] += 1
            elif not e0 and actual == ONE:
                counts["identity"] += 1
            else:
                counts["wrong_unit"] += 1
    require(len(touched) == 5700 and counts == Counter(
        total=10761, ordinary=10758, old_pass=2613, sign=538, identity=2, wrong_unit=2073), counts)
    print("10,761 local discrepancies at 5,700 k.", dict(counts))


def verify_rough(rows):
    for k in ROUGH:
        for n in (2*k-1, 2*k+1):
            for m in range(1, 1025):
                for sign in (-1, 1):
                    z = m*n+sign
                    if z % 8 == (1 if sign == 1 else 5):
                        require(pell_mod(n, z)[1] != 0, (k, z))
    results = [tuple(map(int, row.split())) for row in rows]
    require([k for k, n, z in results if not n and not z] == ROUGH, results)
    for k, n, z in results:
        if z:
            require(n in indices(k) and 1 < z <= n*2**32+1 and pell_mod(n, z)[1] == 0, (k, n, z))
    print("No prime divisor on either side through multiplier 2^32 at", ROUGH)


# Fingerprints from a separate GMP calculation squaring both coordinates.
# Full equality and failure are decided before reducing for display.
# (n, bit length, X, Y, (X^2-2Y^2-1)/Q), last three reduced modulo 10^9+7.
DIRECT = [
    (74381, 94578, 228390051, 259902917, 257248588),
    (75209, 95631, 754023211, 694886466, 613557206),
    (75389, 95860, 246351664, 93251514, 459864617),
    (76541, 97325, 139809666, 395650352, 883944594),
    (79901, 101597, 232031280, 194682379, 933383597),
    (80777, 102711, 204142516, 323531939, 335607152),
    (82217, 104542, 461808649, 22462067, 530935228),
    (82469, 104863, 984116692, 229427600, 455283719),
    (82529, 104939, 655234355, 186535295, 296882419),
    (82889, 105397, 383895092, 71316364, 199084806),
    (83561, 106251, 288080871, 646236895, 99631898),
    (84521, 107472, 657128168, 309257643, 402341668),
]


def requests(ns):
    return "".join(f"{n} {predict(n)[1]} {int(n in PASS)}\n" for n in ns)


def verify_large(rows, required):
    expected = {n: (bits, x, y, f) for n, bits, x, y, f in DIRECT}
    require(list(expected) == [2*k-1 for k in LARGE_K], "lower neighbours")
    saved_rows = (HERE/"norm-seven-powers.txt").read_text().splitlines()
    saved = {int(line.split()[0]): line.split() for line in saved_rows}
    require(len(saved) == len(saved_rows) == 78, "stored power count")
    seen = set()
    for row in rows:
        n, bits, x, y, f, verdict, j, match = row.split()
        n = int(n)
        require(prime(n) and int(j) == predict(n)[1], row)
        if n in required:
            require(n not in seen and predict(n)[2] != 0, row)
            require(row.split() == saved[n], ("power replay", row))
            if n in expected:
                require(tuple(map(int, [bits, x, y, f])) == expected[n], row)
            require(verdict == "failure" and match == "mismatch" and int(f) != 0, row)
            seen.add(n)
        else:
            require(n in PASS or n in (17, 19, 31, 103), row)
            require((verdict, match) ==
                    (("lift", "match") if n in PASS else ("failure", "mismatch")), row)
    require(seen == set(required), seen)
    print(f"All {len(seen)} lower neighbours fail the prediction and integer lift.")
    if len(seen) == 78:
        print("Norm 7 alone excludes 5,781 pairs, including all 523 through k = 42,428.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    scan = parser.add_mutually_exclusive_group()
    scan.add_argument("--scan", type=Path, help="compiled scan_factors.c, full local sample")
    scan.add_argument("--rows", nargs="+", type=Path, help="saved disjoint outputs of --all")
    rough = parser.add_mutually_exclusive_group()
    rough.add_argument("--rough", type=Path, help="compiled scan_factors.c, seven two-sided searches")
    rough.add_argument("--rough-rows", type=Path, help="saved output of the two-sided searches")
    full = parser.add_mutually_exclusive_group()
    full.add_argument("--powers", type=Path, help="compiled pell_lift.c, full large powers")
    full.add_argument("--power-rows", nargs="+", type=Path, help="saved --targets outputs")
    parser.add_argument("--coverage", action="store_true",
                        help="verify the stored local checks and include all 78 powers when requested")
    args = parser.parse_args()
    controls()
    ks = indices_check()
    required = coverage(ks) if args.coverage else [2*k-1 for k in LARGE_K]
    if args.scan:
        rows = subprocess.check_output([args.scan.resolve(), "0", str(2**23), "--all"],
            input="".join(f"{k}\n" for k in sorted(ks)), text=True)
        compare(rows.splitlines(), ks)
    elif args.rows:
        compare((s for f in args.rows for s in f.read_text().splitlines()), ks)
    if args.rough:
        rows = subprocess.check_output([args.rough.resolve(), "1024", str(2**32)],
            input="".join(f"{k}\n" for k in ROUGH), text=True)
        verify_rough(rows.splitlines())
    elif args.rough_rows:
        verify_rough(args.rough_rows.read_text().splitlines())
    if args.powers:
        ns = PASS + [17, 19, 31, 103] + required
        rows = subprocess.check_output([args.powers.resolve(), "--targets"],
            input=requests(ns), text=True)
        require([int(row.split()[0]) for row in rows.splitlines()] == ns, "target order")
        verify_large(rows.splitlines(), required)
    elif args.power_rows:
        verify_large((s for f in args.power_rows for s in f.read_text().splitlines()), required)


if __name__ == "__main__":
    main()
