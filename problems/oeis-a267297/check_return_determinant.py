#!/usr/bin/env python3
"""Check long-period ratio examples, the previous open set and a support cutoff."""
import argparse
from collections import Counter
from math import gcd, lcm
from pathlib import Path

from check_h2_candidates import prime_table
from check_large_local import exact
from check_norm_seven import DELTA, ONE, all_k, epsilon, local, power, predict, ratio, require
from check_paired_seven import TAG, runs
from check_period_gap import local_half

HERE = Path(__file__).resolve().parent
LIMIT = 32000000
# k, n, z, (z-(2/z))/n, signed local period, predicted exponent
WITNESSES = (
    (91785, 183569, 134089119684869, 730456230, 365228115, 59628),
    (117621, 235241, 208790367872629, 887559430, 443779715, 119691),
    (164319, 328637, 220288885684969, 670310664, 335155332, 189511),
    (196491, 392983, 270044021721121, 687164640, 28631860, 329406),
)


def pair(ks):
    require(231 in ks, "indices")
    for n, R, rows in [
            (461, 23147352, [(14753, 8, 418), (2667732317, 2893419, 277)]),
            (463, 368460, [(85193, 92, 114), (18543149, 4005, 298)])]:
        require(n*n < R == lcm(*(o for _, o, _ in rows)) and R % n, n)
        require(len({h for _, _, h in rows}) == 2, n)
        for z, o, h in rows:
            w = ratio(3, 1, z)
            require(local(n, z) == o and 0 <= h < n, (n, z))
            require(power(w, 2*R, z) == power(DELTA, 2*h, z), (n, z, h))
        Q = exact(n)[1]
        e, rem = divmod(Q-epsilon(n), 2*n)
        require(not rem and e % R == {461: 19583103, 463: 180228}[n], n)
        require(power(ratio(3, 1, Q), n*e, Q) != ONE, n)
        print("n, divisor of every signed period, distinct roots", n, R, rows)


def pair651(ks, binary):
    require(651 in ks, "indices")
    n = 1301
    q = exact(n)[1]
    e, rem = divmod(q-epsilon(n), 2*n)
    w = ratio(3, 1, q)
    require(not rem and e % n == 386 and power(w, e, q) == power(DELTA, 448, q)
            and power(w, n*e, q) == ONE, n)
    # The order test also runs in controls using trial division for the smooth part.
    require(runs(binary, [], [n]) == ["1301 166 773168779 362417943 1"], n)
    n, z, m, b = 1303, 690589, 530, 876
    q = exact(n)[1]
    c, j, e0 = predict(n)
    require(c and e0 and j*pow(e0, -1, n) % n == b and m*n == z-epsilon(z), n)
    w = ratio(3, 1, z)
    require(local(n, z) == 5 and not local_half(n, z), n)
    require(power(w, n*m, z) == ONE and power(w, m, z) == (292002, 621709)
            and power(DELTA, b*m % n, z) == (432084, 245608), n)
    # A signed return must be a multiple of 5. Any multiple in range
    # doubles into the upper half if it was not there already.
    w = ratio(3, 1, q)
    u = power(w, 2*n*5, q)
    h = LIMIT//5
    lo = h//2+1
    step = 2*u[0] % q
    prev, cur = (power(u, i, q)[0] for i in (lo-1, lo))
    for i in range(lo, h+1):
        require(cur != 1, (n, 5*i))
        prev, cur = cur, (step*cur-prev) % q
    require(prev == power(u, h, q)[0] and cur == power(u, h+1, q)[0], n)
    print("k=651: lower half passes with ratio 1 and period above", LIMIT,
          "upper half fails with ratio 1303 and period above", LIMIT)


def factors(old):
    large = []
    for k, n, z, m, o, b in WITNESSES:
        require(k in old and abs(n-2*k) == 1, k)
        # local checks divisibility and rules out all possible prime divisors of
        # z up to its square root, then verifies the order by powers and traces.
        require(local(n, z) == o and m*n == z-epsilon(z), (n, z))
        C, j, e = predict(n)
        require(C and e and b == j*pow(e, -1, n) % n, n)
        w = ratio(3, 1, z)
        require(power(w, n*m, z) == ONE and
                power(w, m, z) != power(DELTA, b*m % n, z), (n, z))
        require(not local_half(n, z), n)
        if o**3 > n**4:
            large.append(n)
        print("Ratio witness, also fails local half", k, n, z, o, b)
    require(large == [183569, 235241, 328637], large)
    return {row[0] for row in WITNESSES}


def controls(binary, half):
    # Use a sieve and division instead of the primorial gcd loop in C.
    ns = (17, 19, 29, 31, 41, 47, 149, 151, 389, 419, 521, 1301)
    q = [exact(n)[1] for n in ns]
    full = [(Q-epsilon(n))//(2*n) for n, Q in zip(ns, q)]
    rest = full.copy()
    prime = prime_table(LIMIT)
    for p in range(2, LIMIT+1):
        if prime[p]:
            for i, x in enumerate(rest):
                while x % p == 0:
                    x //= p
                    rest[i] = x
    expected, halves = [], []
    for n, Q, e, b in zip(ns, q, full, rest):
        a = e//b
        w = ratio(3, 1, Q)
        x, y = power(w, n*a, Q)
        g = gcd(Q, x-1, y)
        expected.append(f"{n} {a.bit_length()} {x%TAG} {y%TAG} {'Q' if g == Q else g}")
        x, y = power(w, n*e, Q)
        g = gcd(Q, x-1, y)
        label = "none-pass" if g == 1 else "full-pass" if g == Q else "partial"
        halves.append(f"{n} {Q.bit_length()} {x%TAG} {y%TAG} {label}")
    require(runs(binary, [], ns) == expected, expected)
    require(runs(half, ['--half'], ns) == halves, halves)
    require([u.split()[-1] for u in expected[:5]] == ["137","37","Q","79361","Q"]
            and expected[-1].endswith(" 1"), expected)
    print("Python/GMP controls including partial, full and empty support", len(ns))


def saved(ks, args):
    old = list(map(int, (HERE/"long-remaining.txt").read_text().split()))[17:]
    require(len(old) == 1175 and old == sorted(set(old)) and set(old) <= ks, "prior list")
    found = factors(old)
    ns = [n for k in old if k <= 200000 for n in (2*k-1, 2*k+1)]
    rows = (HERE/"return-support.txt").read_text().splitlines()
    require(len(ns) == len(rows) == 314 and 400001**4 < LIMIT**3, "support")
    sizes = []
    for n, row in zip(ns, rows):
        nn, bits, x, y, g = map(int, row.split())
        require(nn == n and 0 < bits < 2*n and 0 <= x < TAG and 0 <= y < TAG and g == 1, row)
        sizes.append(bits)
    require((min(sizes), max(sizes)) == (4, 1093), sizes)
    if args.recompute:
        require(runs(args.support, [], ns) == rows, "GMP support replay")
    print("Support rows", len(rows), "recomputed" if args.recompute else "read from file")

    cases = old[:3]
    ns = [2*k-1 for k in cases]
    rows = (HERE/"determinant-half.txt").read_text().splitlines()
    require(cases == [86871, 86889, 87285] and len(rows) == len(cases), cases)
    for n, row in zip(ns, rows):
        nn, bits, x, y, label = row.split()
        require(int(nn) == n and int(bits) == exact(n)[1].bit_length() and
                0 <= int(x) < TAG and 0 <= int(y) < TAG and label == 'none-pass', row)
    if args.recompute:
        require(runs(args.half, ['--half'], ns) == rows, "GMP half replay")
    print("Half powers", cases, "recomputed" if args.recompute else "read from file")

    remaining = sorted(set(old)-found-set(cases))
    require(remaining == list(map(int, (HERE/'determinant-remaining.txt').read_text().split())),
            "new list")
    require(len(ks) == 7369 and len(remaining) == 1168 and remaining[0] == 87969 and
            Counter(k % 12 for k in remaining) == {3: 582, 9: 586} and
            sum(k < remaining[0] for k in ks) == 954, "coverage")
    print("Reusing earlier exclusions,", len(ks)-len(remaining), "of", len(ks),
          "with", len(remaining), "remaining from", remaining[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--support", type=Path, required=True, help="compiled check_return_support")
    parser.add_argument("--half", type=Path, required=True, help="compiled check_large_local")
    parser.add_argument("--recompute", action="store_true", help="repeat all 317 large tests")
    args = parser.parse_args()
    ks = all_k()
    pair(ks)
    controls(args.support, args.half)
    pair651(ks, args.support)
    saved(ks, args)


if __name__ == "__main__":
    main()
