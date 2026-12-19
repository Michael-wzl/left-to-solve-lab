#!/usr/bin/env python3
"""Check local sign obstructions at all indices and replay the finite twin list."""
import argparse
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import subprocess

from check_coverage import build_rows, published_cases
from check_h2_candidates import pell_mod, prime_table
from check_pair_residues import pell_pair_mod, require

SIDE = 100_000
JOINT = 20_332
DIRECT = 30_000
TRIAL_LIMIT = 3_000_000
DIRECT_HASH = "0c77e50b7312665bcab924e9e41142ccf838c2456c51daf664c6307a9ebfb2fa"


def factors(x, primes):
    """All distinct prime factors. Raise if the available trial primes do not suffice."""
    require(x > 0, x)
    for r in primes:
        if r*r > x:
            break
        if x % r == 0:
            yield r
            while x % r == 0:
                x //= r
    else:
        require(x <= TRIAL_LIMIT**2, ("unresolved cofactor", x))
    if x > 1:
        yield x


def prime(x, primes):
    return x > 1 and next(factors(x, primes)) == x


def divisors(k):
    for i in range(1, isqrt(k)+1):
        if k % i == 0:
            yield i
            if i*i != k:
                yield k//i


def raised(base, exponent, z):
    # The large historical table only guarantees a divisor. Check the period
    # separately so exponent reduction never relies on its primality.
    require(pow(base, z-1, z) == 1, ("period", base, z))
    return pow(base, exponent, z)


def inputs(k, n, z):
    # Q and E are needed only modulo 4(z-1) and z-1 respectively.
    require(n in (2*k-1, 2*k+1) and k >= 7 and k % 6 == 3, (k, n))
    require(z % 4 == 1 and pell_pair_mod(n, z)[0] == 0, ("divisor", n, z))
    q = pell_mod(n, 4*(z-1))[1]
    a, h = pell_mod(k, 4*(z-1))
    e = a*(h*h-1)//4 % (z-1)
    root = (-1)**(k//2 + (n < 2*k)) % z
    w = pell_pair_mod(4*k, 2*z)[0]
    require(w % 2 == 0 and (-1)**(k//2)*(w//2) % z == root, ("root", k, z))
    require(q % 4 == 1 and e % 2 == 0, ("parity", k, z))
    return q//4, e, root


def index_sign(i, d, z):
    a, h = pell_mod(i, z)
    sign = -1 if i % 8 in (3, 5) else 1
    return raised((-1)**(i//2)*a, d, z) == raised(h, d, z) == sign % z


def joint_index(i, e, root, z):
    a, h = pell_mod(i, z)
    return raised(a, e, z) == raised(h, e, z) == (root if i % 8 in (3, 5) else 1)


def candidate_indices(z, primes):
    # The prime index is a factor of z - (2/z). Its residue mod 4 fixes the side.
    for n in factors(z-1 if z % 8 == 1 else z+1, primes):
        k = n//2 + (n % 4 == 1)
        if k >= 7 and k % 6 == 3 and prime(4*k-n, primes) and not pell_mod(n, z)[1]:
            yield k, n


def spectrum(stream):
    primes = [r for r, mark in enumerate(prime_table(TRIAL_LIMIT)) if mark]
    counts = Counter()
    side_hits, joint_hits = [], []
    lines = iter(stream)
    for g in range(1, SIDE+1):
        modes = ["side", "joint"] if g <= JOINT and g % 4 == 0 else ["side"]
        for mode in modes:
            label, index, value = next(lines).split()
            require((label, int(index)) == (mode, g), ("missing gcd", mode, g))
            x = int(value)
            step = 2*g if mode == "side" else g
            if x <= step:
                continue
            for z in factors(x, primes):
                if z % 4 != 1 or (z-1) % step:
                    continue
                counts[mode] += 1
                for k, n in candidate_indices(z, primes):
                    d, e, root = inputs(k, n, z)
                    if mode == "joint":
                        if gcd(2*e, z-1) == g:
                            j5, j7 = raised(5, e, z), raised(7, e, z)
                            joint_hits.append((g, k, n, z, root, j5, j7))
                        continue
                    if gcd(d, z-1) != g:
                        continue
                    require(raised(5, d, z) == raised(-7, d, z) == z-1, ("signs", k))
                    if k % 5 and raised(31, 2*d, z) != z-1:
                        side_hits.append((g, k, n, z, 31, raised(31, 2*d, z)))
                    else:
                        require(k % 61 == 0 and not index_sign(61, d, z), ("survivor", k))
                        residue = raised(pell_mod(61, z)[1], d, z)
                        require(residue != z-1, ("P61", k))
                        side_hits.append((g, k, n, z, 61, residue))
    require(next(lines, None) is None, "unexpected trailing data")
    require(counts == {"side": 4473, "joint": 1821}, counts)
    require(side_hits == [(42596, 231, 463, 85193, 31, 1),
                          (47028, 1959, 3919, 94057, 31, 1),
                          (78322, 19581, 39161, 313289, 61, 90656)], side_hits)
    require(joint_hits == [(136, 9, 17, 137, 136, 136, 1),
                           (20332, 1695, 3389, 20333, 1, 1, 1)], joint_hits)
    print("Candidate exponent and prime pairs:", dict(counts))
    print("Single-side hits (g, k, n, z, failing test, residue):", side_hits)
    print("Joint candidates (g, k, n, z, R, 5^E, 7^E):", joint_hits)


def reference():
    """Slower, standard-library alternative to the GMP gcd loop."""
    for g in range(1, SIDE+1):
        yield f"side {g} {gcd(5**g+1, (-7)**g+1)}"
        if g <= JOINT and g % 4 == 0:
            yield f"joint {g} {gcd(5**g-1, 7**g-1)}"


def finite():
    rows = build_rows()
    primes = prime_table(2_000_001)
    twins = [k for k in range(7, 1_000_001, 2) if primes[2*k-1] and primes[2*k+1]]
    require(sorted(rows) == twins and len(rows) == 7369, "twin coverage")
    count = Counter()
    direct = []
    for k in twins:
        n, z = rows[k]
        if not z:
            if k <= DIRECT:
                direct.append(k)
            continue
        d, e, root = inputs(k, n, z)
        count["witness"] += 1
        if gcd(d, z-1) <= SIDE:
            count["small gcd"] += 1
        if raised(5, e, z) != root:
            continue
        if k <= DIRECT:
            direct.append(k)
        count["5"] += 1
        if raised(7, e, z) != root:
            continue
        count["5 and 7"] += 1
        if k % 5 and raised(31, 2*e, z) != root:
            continue
        count["also conditional 31"] += 1
        if not all(joint_index(i, e, root, z) for i in divisors(k)):
            continue
        count["all joint"] += 1
        require((k, n, z, e, root) == (24969, 49939, 99877, 0, 1), (k, n, z))
        _, e2, root2 = inputs(k, 49937, 2297101)
        require((root2, raised(5, e2, 2297101)) == (2297100, 1610466), k)
    require(count == {"witness": 5703, "small gcd": 4574, "5": 124, "5 and 7": 43,
                      "also conditional 31": 23, "all joint": 1}, count)
    require(len(direct) == 67 and sum(k <= DIRECT for k in twins) == 401, direct)
    rest = [k for k in twins if k > DIRECT and not rows[k][1]]
    require(rest == published_cases()[32:] and len(rest) == 1606 and rest[0] == 31065,
            "remaining list")
    print("Historical witnesses and successive local passes:", dict(count))
    print("A second divisor detects the last case at 24969.")
    return direct


def check_direct(keys, data):
    require([int(line.split()[0]) for line in data.splitlines()] == keys, "direct input")
    require(sha256(data).hexdigest() == DIRECT_HASH, "direct fingerprints")
    print("All 67 remaining lower-modulus powers fail. All 401 cases through 30,000 fail 5^E.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--gmp", type=Path, help="run the gcd and direct checks using sign_powers")
    group.add_argument("--reference", action="store_true", help="run the slower Python gcd loop")
    args = parser.parse_args()
    keys = finite()
    if args.gmp:
        binary = args.gmp.resolve()
        spectrum(subprocess.check_output([binary, "spectrum"], text=True).splitlines())
        data = subprocess.check_output([binary, "direct"], input="".join(f"{k}\n" for k in keys).encode())
        check_direct(keys, data)
    elif args.reference:
        spectrum(reference())
        print("Use --gmp for the 67 direct checks.")
    else:
        print("Use --gmp for the all-index gcd bounds and the 67 direct checks.")


if __name__ == "__main__":
    main()
