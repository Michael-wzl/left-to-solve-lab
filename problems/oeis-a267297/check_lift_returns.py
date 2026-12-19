#!/usr/bin/env python3
"""Check fixed-input return times, the P_149 example, and optionally all 474 powers."""
import argparse
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess

from check_pell_lift import ONE, exponent, lift, pell, power, prime, prime_table, ratio, require


# Each row gives the first return to <beta> via the prime factors of the
# claimed time, with repetitions. No factorization of P_n is needed.
RETURNS = {
    17: [2, 2, 17, 61],
    19: [2, 2, 2, 19, 19, 31],
    29: [3, 113, 269, 337],
    31: [2, 2, 2, 2, 3, 7, 31, 3299],
    41: [3, 7, 7, 19, 29, 59, 239, 4663],
    43: [2, 2, 2, 2, 2, 7, 19, 43, 646962221],
}
PASS_INDICES = [29, 41, 101, 523, 1301, 13339, 28183]
# First five columns, with one space between fields, from direct squaring
# of coefficient pairs. The C replay instead uses consecutive real coordinates.
EXPECTED_DIGEST = "2a72ca4e0fd36cf5ba6c01025f430d9276a9098148a140e33dd36c215d731189"


def centered(n, a):
    """The integer coefficient test of LiftReturns.lean for small a."""
    q = pell(n)[1]
    x, y = 1, 0
    for _ in range(a):
        x, y = 3*x + 2*y, x + 3*y
    for b in range((n+1)//2):
        c, d = pell(b)
        for sign in (-1, 1):
            if (x*c + 2*y*sign*d) % q == 0 or (y*c + x*sign*d) % q == 0:
                return True
    return False


def first_returns():
    for n in range(3, 50, 2):
        q = pell(n)[1]
        w = ratio(3, 1, q)
        for a in range(1, 2*n+1):
            hit = lift(power(w, a, q), q)[2] == 0
            require(hit == centered(n, a) and (not hit or n < 4*a), (n, a, hit))

    for n, factors in RETURNS.items():
        q = pell(n)[1]
        w = ratio(3, 1, q)
        r = prod(factors)
        e = exponent(q)//(2*n)
        # Independently build the target set of 2n powers for these small n.
        subgroup = {power((3, 2), i, q) for i in range(2*n)}
        require(len(subgroup) == 2*n and power(w, r, q) in subgroup, (n, r))
        for f in set(factors):
            require(prime(f) and power(w, r//f, q) not in subgroup, (n, f))
        require((e % r == 0) == (n in PASS_INDICES) == (lift(power(w, e, q), q)[2] == 0), n)
        print(f"n={n}, r={r}, e={e}, returns at e: {e % r == 0}")
    for k, expected in [(9, 4), (15, 3), (21, 133)]:
        p, t = 2*k-1, 2*k+1
        require(gcd(prod(RETURNS[p]), prod(RETURNS[t])) == expected, k)


def radical_coefficient(d, e, modulus):
    """Coefficient of sqrt(d) in (1+sqrt(d))^e modulo modulus."""
    x, y = 1, 0
    for bit in bin(e)[2:]:
        x, y = (x*x+d*y*y) % modulus, 2*x*y % modulus
        if bit == "1":
            x, y = (x+d*y) % modulus, (x+y) % modulus
    return y


def verify_prime(n, d, factors):
    """n+1 certificate using already proved distinct primes in factors."""
    require(n % 2 == 1 and gcd(n, d*(1-d)) == 1, n)
    require(radical_coefficient(d, n+1, n) == 0, n)
    require(prod(factors) > isqrt(n)+1 and len(factors) == len(set(factors)), n)
    for r in factors:
        require((n+1) % r == 0, (n, r))
        require(gcd(n, radical_coefficient(d, (n+1)//r, n)) == 1, (n, r))


def large_factor():
    # Source for z: OEIS A264137, row 149. All arithmetic checked here.
    z = 25033433662289323209446285522381470904942857
    h = 15258494974757
    b = 2609598314517337565873943746569027
    c = 382122007717027102605732851
    leaves = [10533883, 1162139873437]
    require(all(prime(r) for r in leaves + [h, 149, 151]), "trial division")
    verify_prime(c, 2, leaves)
    verify_prime(b, 2, [c])
    verify_prime(z, 5, [b])
    q = pell(149)[1]
    require(q == h*z and h < z, "P_149")
    g = gcd(exponent(q), exponent(z))
    require(g == gcd(exponent(h), exponent(z)) == 894, g)
    # 28 choices for a, 57 for b. Any collision up to sign would
    # give a relation with 2*|delta a|+|delta b| at most 110.
    require(max(pell(110)) < z and 2*28*57 > g, "rectangle")
    w = ratio(3, 1, z)
    require(power(w, exponent(q), z) != ONE, "local ordinary test")
    w = ratio(3, 1, q)
    require(lift(power(w, exponent(q)//298, q), q)[2] % 1000000007 == 555874567, "lift")
    print(f"P_149 = {h} * {z}, certified primes, g={g}")


def pairs():
    flags = prime_table(30001)
    ks = [k for k in range(7, 15001, 2) if flags[2*k-1] and flags[2*k+1]]
    require(len(ks) == 237, "pair count")
    # Consecutive odd Pell numbers computed by the two-step recurrence.
    a, q = 1, 1
    exponents = {}
    for n in range(1, 30002, 2):
        if flags[n] and n >= 17:
            require(exponent(q) % (2*n) == 0, n)
            exponents[n] = exponent(q)//(2*n)
        a, q = 3*a+4*q, 2*a+3*q
    for k in ks:
        require(gcd(exponents[2*k-1], exponents[2*k+1]) == 3, k)
        require(not all(n in PASS_INDICES for n in (2*k-1, 2*k+1)), k)
    return ks


def verify_twins(output, ks):
    lines = output.splitlines()
    require(lines[0] == "n bits X_mod Y_mod quotient_mod verdict", "header")
    rows = [line.split() for line in lines[1:]]
    require([int(row[0]) for row in rows] == [n for k in ks for n in (2*k-1, 2*k+1)], "coverage")
    for row in rows:
        require(len(row) == 6 and row[5] in ("lift", "failure"), row)
        require((int(row[4]) == 0) == (row[5] == "lift"), row)
    tags = "".join(" ".join(row[:5])+"\n" for row in rows).encode("ascii")
    require(sha256(tags).hexdigest() == EXPECTED_DIGEST, "independent residue check")
    hits = [int(row[0]) for row in rows if row[5] == "lift"]
    require(hits == PASS_INDICES, hits)
    print(f"{len(ks)} pairs. Both fail at {len(ks)-len(hits)}. Only these n pass: {hits}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--twins", type=Path, help="compiled pell_lift.c for the full fixed-input scan")
    args = parser.parse_args()
    first_returns()
    large_factor()
    ks = pairs()
    print(f"Short-exponent gcd verified for {len(ks)} genuine pairs.")
    if args.twins:
        output = subprocess.check_output([args.twins.resolve(), "--twins"], text=True)
        verify_twins(output, ks)


if __name__ == "__main__":
    main()
