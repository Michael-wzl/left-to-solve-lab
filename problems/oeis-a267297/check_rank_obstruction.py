#!/usr/bin/env python3
"""Check rank obstructions for both orientations of a Pell prime-index pair."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt, lcm
from pathlib import Path
import subprocess

from check_h2_candidates import pell_mod, prime_table
from check_multipliers import trace
from check_pell_lift import ONE, exponent, lift, pell, power, prime, ratio, require
from check_lift_returns import first_returns


# k, two period lcms, their gcd, and enough prime divisors of each
# Pell number to certify the conflict without running the full search.
CONFLICTS = [
    (14055, 37959, 537277, 1, [2133979061], [30206787493]),
    (71631, 6747, 137437, 1, [11174357, 743524589], [39379273861]),
    (92415, 419, 5377, 1, [154886701], [1987672573]),
    (147975, 938977, 1796, 1, [1667335825037], [1063055993]),
    (188265, 9481, 107893092, 1, [7139780821], [138562673, 883149522557]),
    (220341, 58909, 109, 1, [51920389693], [2209574533]),
    (565941, 197313, 1704, 3, [446670460757], [3857450449]),
    (846789, 181, 13, 1, [613075597], [176132009]),
]


def factors(n):
    """Yield (prime, exponent) by trial division on small integers."""
    p = 2
    while p*p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            yield p, a
        p = 3 if p == 2 else p+2
    if n > 1:
        yield n, 1


@lru_cache(maxsize=50000)
def rank(p, a=1):
    """First Pell index divisible by the odd prime power p^a."""
    modulus = p**a
    d = (p-(1 if p % 8 in (1, 7) else -1))*p**(a-1)
    require(pell_mod(d, modulus)[1] == 0, (p, a, d))
    for f, _ in factors(d):
        while d % f == 0 and pell_mod(d//f, modulus)[1] == 0:
            d //= f
    return d


def compatible(i, s):
    """Could i and s divide the raw I and S periods of a passing pair?
    Uses the k-free congruence conditions, omitting actual primality.
    Each component stores the lcm of its odd parts and possible locations.
    """
    if i % 2 == 0 or i % 9 == 0 or s % 9 == 0 or 3 % gcd(i, s):
        return False
    components = [(3, {"K"})]
    for side, value in (("I", i), ("S", s)):
        for p, a in factors(value):
            if p in (2, 3):
                continue
            d = rank(p, a)
            low = d & -d
            odd = d//low
            if side == "I":
                if low not in (1, 4):
                    return False
                options = {"K"} if low == 1 else {"I"}
            else:
                options = {"K", "S"} if low == 2 else {"S"}
            rest = []
            for seen, choices in components:
                if gcd(odd, seen) == 1:
                    rest.append((seen, choices))
                else:
                    odd = lcm(odd, seen)
                    options &= choices
            if not options:
                return False
            components = rest + [(odd, options)]
    return True


def indices(k):
    """Inert index, split index."""
    sign = 1 if k % 4 == 1 else -1
    return 2*k+sign, 2*k-sign


def eligible_at(k, i, s):
    """Direct necessary congruences for the given k, including index factors."""
    ni, ns = indices(k)
    return ((pell_mod(ni, 2*ni*i)[1]+1) % (2*ni*i) == 0
            and (pell_mod(ns, 2*ns*s)[1]-1) % (2*ns*s) == 0)


def local(n, z):
    """Exact return modulo a prime factor. None if the proposed factor is composite."""
    require(z > 1 and z % 8 in (1, 5) and pell_mod(n, z)[1] == 0, (n, z))
    # Any prime dividing z also divides P_n and must be 2*j*n ± 1.
    for j in range(1, (isqrt(z)+1)//(2*n)+1):
        if z % (2*j*n-1) == 0 or z % (2*j*n+1) == 0:
            return None
    m = exponent(z)
    require(m % (2*n) == 0, (n, z, m))
    w = ratio(3, 1, z)
    require(power(w, m, z) == ONE, (n, z, m))
    r = m//(2*n)
    # In the cyclic local group the 2n-th roots are exactly <beta>.
    for f, _ in factors(r):
        while r % f == 0 and power(w, 2*n*(r//f), z) == ONE:
            r //= f
    # Independent verification by traces. In this field the trace of a
    # norm-one element is 2 only at the identity.
    t = 22*pow(7, -1, z) % z
    require(trace(2*n*r, t, z) == 2, (n, z, r))
    for f, _ in factors(r):
        require(trace(2*n*(r//f), t, z) != 2, (n, z, f))
    return r


def controls():
    first_returns()
    for p, d in [(3, 4), (13, 7), (19, 20), (59, 20), (181, 91),
                 (269, 15), (419, 140), (3299, 1100)]:
        require(prime(p) and rank(p) == d, (p, d))
        require(next(n for n in range(1, d+1) if pell(n)[1] % p == 0) == d, (p, "direct"))
    require(rank(3, 2) == 12, 9)
    # The same contradiction applies after cubing the input at k=15.
    for n, r in [(29, 30731367), (31, 34362384)]:
        q = pell(n)[1]
        w3 = power(ratio(3, 1, q), 3, q)
        require(lift(power(w3, r//3, q), q)[2] == 0, n)
        for p, _ in factors(r//3):
            require(lift(power(w3, r//(3*p), q), q)[2] != 0, (n, p))
    require(gcd(30731367, 34362384) == 3 and 30731367 % 269 == 34362384 % 3299 == 0, 15)
    require(not compatible(269, 3299) and not compatible(3*269, 3*3299), 15)
    for k, i, s, g, left, right in CONFLICTS:
        ni, ns = indices(k)
        require(prime(ni) and prime(ns) and gcd(i, s) == g and 3 % g == 0, k)
        for n, zs, r in ((ni, left, i), (ns, right, s)):
            require(all(prime(z) for z in zs), (n, zs))
            require(lcm(*(local(n, z) for z in zs)) == r, (n, r))
        require(compatible(i, 1) and compatible(1, s), (k, "individual"))
        require(not compatible(i, s) and not eligible_at(k, i, s), (k, "joint"))
    for n, r, sign, rem in [(184829, 419, -1, 207), (184831, 5377, 1, 2054)]:
        require(pell_mod(n, 2*n*r)[1] == (sign+2*n*rem) % (2*n*r), n)
    require(5377 == 19*283, 92415)
    print("Verified the eight local conflicts and the coprime periods for w^3 at k=15.")


def validate_graph(bound=120):
    # Exhaustive comparison with direct congruences over a complete period
    # for every pair of small moduli. Fix k = 3 mod 12 (S upper, I lower).
    # Allow the other orientation by also using k = 9 mod 12.
    def admissible(side, r):
        if side == "I" and r % 2 == 0:
            return 1, set()
        # A common period for the A,P divisibility conditions and k mod 12.
        step = 12
        for p, a in factors(r):
            step = lcm(step, 2**a if p == 2 else rank(p, a))
        result = set()
        for k in range(3, step, 6):
            ni, ns = indices(k)
            n, sign = (ni, -1) if side == "I" else (ns, 1)
            if (pell_mod(n, 2*r)[1]-sign) % (2*r) == 0:
                result.add(k)
        return step, result

    tables = {(side, r): admissible(side, r) for side in ("I", "S") for r in range(1, bound+1)}
    for i in range(1, bound+1):
        for s in range(1, bound+1):
            m, left = tables["I", i]
            n, right = tables["S", s]
            g = gcd(m, n)
            meet = {x % g for x in left} & {y % g for y in right}
            require(bool(meet) == compatible(i, s), (i, s, meet))
    print(f"Graph and direct congruences agree on {bound**2} ordered pairs.")


def density_check():
    counts = Counter()
    for p, flag in enumerate(prime_table(500000)):
        if not flag or p == 2:
            continue
        i = not compatible(p, 1)
        s = not compatible(1, p)
        counts["total"] += 1
        counts["I"] += i
        counts["S"] += s
        counts["both"] += i and s
    require(counts == {"total": 41537, "I": 20739, "S": 11006, "both": 6462}, counts)
    print("Odd primes through 500000 and excluded counts:", dict(counts))


def summarize(rows, ks):
    hits = defaultdict(lambda: [1, 1])
    seen = set()
    for line in rows:
        k, n, z = map(int, line.split())
        require(k in ks and n in indices(k) and 0 < exponent(z) <= (1 << 23)*n, line)
        require((n, z) not in seen, line)
        seen.add((n, z))
        r = local(n, z)
        if r is not None:
            side = indices(k).index(n)
            hits[k][side] = lcm(hits[k][side], r)
    counts = Counter()
    joint = []
    for k, (i, s) in sorted(hits.items()):
        fixed = eligible_at(k, i, s)
        if 3 % gcd(i, s):
            label = "period gcd"
        elif i % 2 == 0 or i % 9 == 0 or s % 9 == 0:
            label = "2 or 3"
        elif not compatible(i, 1) or not compatible(1, s):
            label = "individual ranks"
        elif not compatible(i, s):
            label = "joint ranks"
            joint.append((k, i, s, gcd(i, s)))
        elif not fixed:
            label = "actual index"
        else:
            label = "passes local checks"
        require(not fixed or label == "passes local checks", (k, i, s))
        counts[label] += 1
    counts["no factor"] = len(ks)-len(hits)
    print("First reason for rejection, or status:", dict(counts))
    print("Conflicts between the sides (k, I, S, gcd):", joint)
    return counts, joint


def all_k():
    flags = prime_table(2000001)
    return {k for k in range(7, 1000001, 2) if flags[2*k-1] and flags[2*k+1]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--scan", type=Path, help="compiled scan_factors.c for the full divisor replay")
    args = ap.parse_args()
    controls()
    validate_graph()
    density_check()
    if args.scan:
        ks = all_k()
        require(len(ks) == 7369, "coverage")
        rows = subprocess.check_output([args.scan.resolve(), "0", str(1 << 23), "--all"],
            input="".join(f"{k}\n" for k in sorted(ks)), text=True)
        counts, joint = summarize(rows.splitlines(), ks)
        require(counts == {"period gcd": 564, "2 or 3": 1862, "individual ranks": 1694,
                           "joint ranks": 8, "actual index": 834,
                           "passes local checks": 738, "no factor": 1669}, counts)
        require(joint == [row[:4] for row in CONFLICTS], joint)


if __name__ == "__main__":
    main()
