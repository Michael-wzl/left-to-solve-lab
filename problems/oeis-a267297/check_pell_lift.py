#!/usr/bin/env python3
"""Exact small controls, optional full-modulus powers and separate divisor search."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import subprocess

from check_h2_candidates import pell_mod, prime_table
from check_pair_residues import pell, prime, require

ONE = (1, 0)
CASES = [31065, 31149, 33375, 33789, 36045, 36051]
ROUGH = [31065, 31149, 36045, 36051]
# Expected n, bits, X, Y, (X^2-2Y^2-1)/Q. Only the final three columns
# are reduced modulo 1000000007, after the full integer check.
EXPECTED = [
    (62129, 78999, 657449762, 813960943, 281035765),
    (62131, 79002, 672356407, 854626057, 545061217),
    (62297, 79213, 316200517, 348548139, 333556017),
    (66749, 84874, 837460883, 926028735, 694349564),
    (67577, 85927, 936855290, 733773393, 182538822),
    (72089, 91664, 517647289, 73221950, 279630692),
    (72101, 91679, 250185887, 89594570, 129486947),
]


def mul(a, b, q):
    x, y = a
    u, v = b
    return (x*u+2*y*v) % q, (x*v+y*u) % q


def power(w, e, q):
    v = ONE
    for bit in bin(e)[2:]:
        v = mul(v, v, q)
        if bit == "1":
            v = mul(v, w, q)
    return v


def ratio(a, b, q):
    """(a+b sqrt(2))/(a-b sqrt(2)) modulo q."""
    t = pow(a*a-2*b*b, -1, q)
    return (a*a+2*b*b)*t % q, 2*a*b*t % q


def lift(v, q):
    x, y = v
    x -= q * (1-x % 2)
    y -= q * (y % 2)
    diff = x*x - 2*y*y - 1
    require(diff % q == 0 and -q <= x < q and -q < y < q, (q, x, y))
    return x, y, diff//q


def exponent(q):
    require(q % 8 in (1, 5), q)
    return q-1 if q % 8 == 1 else q+1


def passes(w, n, q):
    """Test the short exponent, then the two prime-power chains."""
    t = exponent(q)
    require(t % (2*n) == 0, n)
    if lift(power(w, t//(2*n), q), q)[2]:
        return False
    for r in (2, n):
        m = t
        while m % r == 0:
            m //= r
            value = power(w, m, q)
            if value != ONE:
                if lift(value, q)[2]:
                    return False
                break
    return True


def norm_one(q):
    by_square = defaultdict(list)
    for x in range(q):
        by_square[x*x % q].append(x)
    for y in range(q):
        for x in by_square[(1+2*y*y) % q]:
            yield x, y


def stats(n, q, points):
    t = exponent(q)
    c = Counter()
    for w in points:
        require(mul(w, (w[0], -w[1]), q) == ONE, w)
        ordinary = power(w, t, q) == ONE
        short = not lift(power(w, t//(2*n), q), q)[2]
        strong = passes(w, n, q)
        require(strong <= short <= ordinary, (q, w))
        c.update({"tested": 1, "ordinary": ordinary, "short": short, "strong": strong})
    print(f"n={n}, Q={q}", dict(c))
    return tuple(c[k] for k in ("tested", "ordinary", "short", "strong"))


def small():
    # All points on a prime and a prime square.
    require(stats(5, 29, norm_one(29)) == (30, 30, 30, 30), 5)
    require(stats(7, 169, norm_one(169)) == (182, 14, 14, 14), 7)

    # At P_17, enumerate every point that passes w^T=1, by CRT.
    q = pell(17)[1]
    a, b = 137, 8297
    require(a*b == q and prime(a) and prime(b), q)
    t = exponent(q)
    left, right = ([w for w in norm_one(z) if power(w, t, z) == ONE] for z in (a, b))
    j = b*pow(b, -1, a)
    points = (((x*j+u*(1-j)) % q, (y*j+v*(1-j)) % q)
              for x, y in left for u, v in right)
    require(stats(17, q, points) == (18496, 18496, 1088, 374), 17)

    # A split auxiliary prime whose point passes ordinary powering but fails the lift.
    w = ratio(31, 32, q)
    require(prime(1087) and 31**2-2*32**2 == -1087 and 1087 % 17 != 1, 1087)
    require(power(w, t, q) == ONE and not passes(w, 17, q), 1087)
    require(lift(power(w, t//34, q), q) == (-379565, -209522, 49504), "mixed roots")
    require(lift(power(ratio(3, 1, q), t//34, q), q) == (245247, -23278, 51960), 7)

    # Also exercise higher n-adic valuations and several inputs at known primes.
    for n in [5, 11, 13, 29, 41, 89, 101, 1361]:
        q = pell(n)[1]
        for a in range(1, 12):
            require(passes(ratio(a, 1, q), n, q), (a, n))
    require(exponent(pell(13)[1]) % 13**2 == 0, "repeated index")
    primes = prime_table(2*max(CASES)+1)
    require(all(primes[2*k-1] and primes[2*k+1] for k in CASES), "ordinary twins")
    old = list(map(int, Path(__file__).with_name("remaining-k.txt").read_text().split()))
    require(old[32:38] == CASES and len(old[38:]) == 1600 and old[38] == 37191, "old list")
    require({r[0] for r in EXPECTED} == {2*k-1 for k in CASES} | {62131}, "power coverage")


def no_small_divisor(binary):
    # For m <= 1024 check both progressions directly. The C program
    # handles the rest, skipping only candidates with a small divisor.
    for k in ROUGH:
        for n in [2*k-1, 2*k+1]:
            for m in range(1, 1025):
                for sign, cls in [(1, 1), (-1, 5)]:
                    z = m*n + sign
                    if z % 8 == cls:
                        require(pell_mod(n, z)[1] != 0, (k, n, z))
    data = "".join(f"{k}\n" for k in ROUGH)
    rows = subprocess.check_output([binary, "1024", str(2**32)], input=data, text=True)
    require([tuple(map(int, s.split())) for s in rows.splitlines()] ==
            [(k, 0, 0) for k in ROUGH], rows)
    print("Neither side has a prime divisor through multiplier 2^32 at", ROUGH)


def verify_output(rows):
    large = [r.split() for r in rows.splitlines()[1:] if int(r.split()[0]) > 60000]
    require([tuple(map(int, row[:5])) for row in large] == EXPECTED, "large residue check")
    require(all(row[5:] == ["failure"] for row in large), "unexpected lift")
    print("All seven large powers failed the integer lift.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--powers", type=Path, help="run the compiled pell_lift program in full")
    parser.add_argument("--scan", type=Path, help="independently run the compiled scan_factors program")
    args = parser.parse_args()
    small()
    if args.powers:
        verify_output(subprocess.check_output([args.powers.resolve(), "--full"], text=True))
    if args.scan:
        no_small_divisor(args.scan.resolve())


if __name__ == "__main__":
    main()
