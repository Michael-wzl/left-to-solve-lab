#!/usr/bin/env python3
"""Reproduce the joint norm-7 calculations and check the stored witnesses."""
import argparse
from functools import lru_cache
from math import gcd, lcm, prod
from pathlib import Path
import subprocess

from check_coverage import build_rows
from check_norm_seven import (DELTA, DIRECT, FACTORS, ONE, all_k, epsilon, lift,
                              local, pell, pell_mod, phase_mismatch, power, predict,
                              ratio, requests, require)
from check_pell_lift import mul

HERE = Path(__file__).resolve().parent
LEFT = list(map(int, (HERE/"remaining-k.txt").read_text().split()))
NEW = LEFT[50:71]
TAG = 10**9+7


def coefficient(a, d, length, N):
    """Coefficient of sqrt(d) in ((a+sqrt(d))^length-1)/N modulo N."""
    x, y, mod = 1, 0, N*N
    for bit in bin(length)[2:]:
        x, y = (x*x+d*y*y) % mod, 2*x*y % mod
        if bit == "1":
            x, y = (a*x+d*y) % mod, (x+a*y) % mod
    require(x % N == 1 and y % N == 0, (N, length, a))
    return y//N


def joint(k):
    p, q = 2*k-1, 2*k+1
    N, eta = p*q, epsilon(p)
    L = 2*k*(k*k-1)
    require(eta == -epsilon(q) and L == lcm(p*p-1, q*q-1), k)
    Y = (coefficient(3, 2, L, N)-3*coefficient(2, -3, L, N)) % N
    B = coefficient(1, 2, L, N)
    J = 4*k*(2+eta)*Y*pow(9, -1, N) % N
    require(gcd(J, N) == gcd(Y, N) == 1, (k, "zero coefficient"))
    # Compute E modulo N using the central Pell number alone.
    x = pell_mod(2*k, 12*N*N)[1]
    E0, rem = divmod((x*(x-2*eta)) % (12*N*N), 12*N)
    require(rem == 0, (k, "central Pell exponent"))
    for n, other in [(p, q), (q, p)]:
        c, j, e0 = predict(n)
        # e_other modulo 3n, so division by 3 is exact here.
        mod = 6*other*n
        e1, rem = divmod((pell_mod(other, mod)[1]-epsilon(other)) % mod, 2*other)
        require(not rem and e1 % 3 == 0 and (2*e1-1-2*eta) % n == 0, k)
        require((8*Y-3*c) % n == (4*B-3*epsilon(n)*e0) % n == 0, (k, n))
        require(J % n == j*(e1//3) % n, (k, n, "joint prediction"))
        require(E0 % n == e0*(e1//3) % n, (k, n, "joint exponent"))
    require((B*J-Y*E0) % N == 0, k)
    require((9*E0-4*k*(2+eta)*B) % N == 0, (k, "central exponent"))
    g, c = adjusted_exponent(p, q)
    require(g == 1 and (c*Y-B) % N == 0, (k, "hit residue"))
    if k == 9:
        require((N, Y, B, J, E0) == (323, 240, 118, 296, 124), k)
    return J, E0


@lru_cache(maxsize=None)
def adjusted_exponent(p, q):
    """Compute g and c by CRT, lifting the exponent when n divides e."""
    g = (p if not predict(p)[1] else 1)*(q if not predict(q)[1] else 1)
    c, modulus = 0, 1
    for n in (p, q):
        _, j, e = predict(n)
        if j == 0:
            continue
        nd = n
        while e == 0:
            nd *= n
            mod = 2*n*nd
            e, rem = divmod((pell_mod(n, mod)[1]-epsilon(n)) % mod, 2*n)
            require(rem == 0, (n, nd))
        c += modulus*((g*e*pow(j, -1, nd)-c)*pow(modulus, -1, nd) % nd)
        modulus *= nd
        require((c*j-g*e) % nd == 0, (n, "lifted residue"))
    return g, c


def adjusted(p, q, z):
    g, c = adjusted_exponent(p, q)
    return mul(power(ratio(3, 1, z), c, z), power((-3, 2), g, z), z)


def strip(value, n):
    while value % n == 0:
        value //= n
    return value


def intersection_controls():
    # The small controls include a zero target, a genuine singular index,
    # and pairs outside H2 exhibiting every possible intersection size.
    for p, q, expected_c, expected in [(5, 11, 2, 1), (11, 13, 260, 11),
                                      (17, 19, 127, 323), (29, 31, 7254, 31),
                                      (41, 43, 256, 43), (13, 29, 91, 1)]:
        D = pell(p)[1]*pell(q)[1]
        primes = [z for n in (p, q) for z, _ in FACTORS.get(n, [(pell(n)[1], 0)])]
        require(prod(primes) == D and len(set(primes)) == len(primes), (p, q))
        require(all(local(n, z) is not None for n in (p, q) for z in primes
                    if pell(n)[1] % z == 0), (p, q, "primes"))
        length = lcm(*(z-epsilon(z) for z in primes))
        w, W = ratio(3, 1, D), adjusted(p, q, D)
        require(power(w, length, D) == power(W, length, D) == ONE, (p, q, "period"))
        g, c = adjusted_exponent(p, q)
        require(c == expected_c, (p, q, c))
        blocked = 1
        for n in (p, q):
            if g % n == 0:
                continue
            R = strip(length, n)
            # Independently enumerate the subgroup of order n in <w> if present.
            u = power(w, R, D)
            while power(u, n, D) != ONE:
                u = power(u, n, D)
            hit = power(DELTA, p*q//n, D) in {power(u, a, D) for a in range(n)}
            require(hit == (power(W, R, D) == ONE), (p, q, n, "intersection"))
            if not hit:
                blocked *= n
        require(blocked == expected, (p, q, blocked))


def obstruction(k, n, z):
    require(n in [2*k-1, 2*k+1] and local(n, z) is not None, (k, n, z))
    require(phase_mismatch(n, z), (n, z, "determinant"))
    W = adjusted(2*k-1, 2*k+1, z)
    require(power(W, strip(z-epsilon(z), n), z) != ONE, (n, z, "order"))


def recurrence(a, g, D):
    x, y = power((3, 1), a, D)
    A, P = pell_mod(g, D)
    f = (P*x-A*y) % D
    require((f == 0) == (power(ratio(3, 1, D), a, D) == power(DELTA, g, D)),
            (a, g, "cross multiplication"))
    return f


def controls():
    # Validate both the recurrence and the characterization of hits.
    for g in [1, 5, 13]:
        A, P = pell(g)
        u, v = P, 3*P-A
        for a in range(100):
            require(recurrence(a, g, 5741*33461) == u % (5741*33461), (a, g))
            u, v = v, 6*v-7*u
    # At 5 the identity prediction passes and no F_a can vanish.
    # At 13 a hit exists even though 13 divides e. The orders at 11 and
    # 13 obstruct a joint hit outside the odd-k hypothesis.
    for n, order, hit, primes in [(5, 3, None, [3]), (11, 319, 29, [11, 29]),
                                  (13, 16731, 11583, [3, 11, 13])]:
        Q = pell(n)[1]
        w = ratio(3, 1, Q)
        require(power(w, order, Q) == ONE and
                all(power(w, order//r, Q) != ONE for r in primes), (n, "order"))
        _, j, _ = predict(n)
        e = (Q-epsilon(n))//(2*n)
        require(power(w, e, Q) == power(DELTA, j, Q), (n, j))
        if hit is None:
            require(j == 0 and all(recurrence(a, 1, Q) for a in range(order)), n)
            require(recurrence(e, n, Q) == 0, n)
        else:
            require(recurrence(hit, 1, Q) == 0, (n, hit))
            while hit % n == 0:
                require(e % n == 0, n)
                hit, e = hit//n, e//n
            require((hit*j-e) % n == 0, n)
    require((11583-29) % gcd(319, 16731) != 0, "even k")


def small_pair(k, J, E0):
    p, q = 2*k-1, 2*k+1
    N, x = p*q, pell(2*k)[1]
    U, V = pell(p)[1], pell(q)[1]
    D, eta = U*V, epsilon(p)
    ep, eq = (U-eta)//(2*p), (V+eta)//(2*q)
    E = ep*eq//3
    require(D == x*x+1 and E == lcm(ep, eq) and E % N == E0 and
            12*N*E == x*(x-2*eta), (k, "central identities"))
    check, half = [], []
    for n, Q, e in [(p, U, ep), (q, V, eq)]:
        v = power(ratio(3, 1, Q), e, Q)
        check.append(v == power(DELTA, predict(n)[1], Q))
        half.append(power(v, n, Q) == ONE)
    combined = power(ratio(3, 1, D), E, D) == power(DELTA, J, D)
    hit = recurrence(E*pow(J, -1, N), 1, D) == 0
    require(all(check) == (all(half) and combined) == (all(half) and hit), k)
    require(not all(check), (k, "simultaneous predictions"))


def check_indices(ks):
    controls()
    intersection_controls()
    singular, small = [], 0
    for k in sorted(ks):
        J, E0 = joint(k)
        for n in [2*k-1, 2*k+1]:
            if not predict(n)[2]:
                singular.append(n)
        if k <= 500:
            small_pair(k, J, E0)
            small += 1
    require(len(ks) == 7369 and singular == [31] and small == 18, singular)
    print(f"Joint formulas at {len(ks):,} pairs. Full product comparisons at {small} pairs.")


def runs(binary, args, values):
    return subprocess.check_output([binary.resolve(), *args], text=True,
                                   input="".join(f"{k}\n" for k in values)).splitlines()


def triples(lines):
    return [tuple(map(int, line.split())) for line in lines]


def witnesses(ks, scan=None, scan_rows=None):
    rows = build_rows()
    require(set(rows) == ks, "index list")
    known = {k: (n, z) for k, (n, z) in rows.items() if z}
    require(len(known) == 5703, "base witnesses")
    opposite = triples((HERE/"paired-opposite.txt").read_text().splitlines())
    require(len(opposite) == len({k for k, n, z in opposite}) == 2051, "opposite sides")
    for k, n, z in opposite:
        require(k in known and n != known[k][0], (k, n, z))
    if scan or scan_rows:
        hits = triples(runs(scan, ["0", str(2**23), "--all"], sorted(ks))
                       if scan else scan_rows.read_text().splitlines())
        require(len(set(hits)) == len(hits) == 10795, "scan rows")
        wanted = {}
        for k, n, z in hits:
            require(k in ks and n in [2*k-1, 2*k+1], (k, n))
            if local(n, z) is None:
                continue
            require(k in known and phase_mismatch(n, z), (k, n, z))
            if known[k][0] != n:
                wanted.setdefault(k, (n, z))
        require(opposite == [(k, *row) for k, row in sorted(wanted.items())], "second witnesses")
    first = [(k, n, z) for k, (n, z) in known.items()]
    for k, n, z in first+opposite:
        obstruction(k, n, z)
    print("Discrepancies at 5,703 pairs, including both sides at 2,051.")
    return sorted(ks-set(known))


def extended_scan(rebuild=None):
    """First hits or zero rows for 39 pairs, including 21 new searches."""
    lines = (HERE/"paired-scan.txt").read_text().splitlines()
    rows = triples(lines)
    require([k for k, n, z in rows] == LEFT[32:71], "scan range")
    if rebuild:
        again = runs(rebuild, ["1024", str(2**32)], LEFT[32:71])
        require(again == lines, "two-sided scanner")
    hits, clear = [], []
    for k, n, z in rows:
        if z:
            require(1024*n+1 < z <= n*2**32+1, (k, n, z))
            obstruction(k, n, z)
            hits.append(k)
            continue
        require(n == 0, k)
        for i in [2*k-1, 2*k+1]:
            for b in range(1, 1025):
                for sign, residue in [(1, 1), (-1, 5)]:
                    f = b*i+sign
                    if f % 8 == residue:
                        require(pell_mod(i, f)[1] != 0, (k, f))
        if k in NEW:
            clear.append(k)
    require(len(hits) == 14 and len(clear) == 14 and min(clear) == 42429, "wide bounds")
    print(f"{len(hits)} additional discrepancies. {len(clear)} new clear pairs in "
          f"{'recomputed' if rebuild else 'saved'} scan through 2^32.")
    return hits


def check_tags(line):
    """Cross-check a stored power against an independently built target."""
    n, bits, x, y, f, verdict, j, comparison = line.split()
    n, bits, x, y, f, j = map(int, (n, bits, x, y, f, j))
    require(verdict == "failure" and comparison == "mismatch", line)
    require(j == predict(n)[1] and j != 0 and predict(n)[2] != 0, line)
    # P_n < 4^n, so this computation gives the exact modulus.
    Q = pell_mod(n, 1 << (2*n))[1]
    require(bits == Q.bit_length() and 0 <= x < TAG and 0 <= y < TAG and 0 < f < TAG, line)
    require((x*x-2*y*y-1-Q*f) % TAG == 0, (n, "norm fingerprint"))
    target = pell_mod(2*j, Q)
    if j % 2:
        target = tuple(-c % Q for c in target)
    tx, ty, norm = lift(target, Q)
    require(norm == 0 and (x, y) != (tx % TAG, ty % TAG), (n, "target"))
    if n == 84857:
        # Second implementation using direct squaring of both coordinates.
        require((bits, x, y, f) == (107899, 951554688, 286530497, 239890119), n)
    return n


def check_powers(ks, unresolved, rebuild=None):
    prior = (HERE/"norm-seven-powers.txt").read_text().splitlines()
    added = (HERE/"paired-powers.txt").read_text().splitlines()
    require(unresolved[28:] == LEFT and unresolved[78:99] == NEW, "coverage boundary")
    require(len(prior) == 78 and len(added) == 21, "power files")
    require([tuple(map(int, line.split()[:5])) for line in prior[-12:]] == DIRECT,
            "prior direct checks")
    ns = [2*k-1 for k in NEW]
    require([check_tags(row) for row in prior+added] ==
            [2*k-1 for k in unresolved[:99]], "all lower neighbours")
    if rebuild:
        fresh = subprocess.check_output([rebuild.resolve(), "--targets"], text=True,
                                        input=requests(ns)).splitlines()
        require(fresh == added, "full power replay")
    require(len(ks) == 7369 and len(unresolved[99:]) == 1567 and
            unresolved[99] == 50751 and sum(k < 50751 for k in ks) == 606, "cutoff")
    print(f"Verified 78 earlier records and {'recomputed' if rebuild else 'stored'} "
          "results for 21 more lower powers.")
    print("5,802 pairs excluded, including all 606 through k = 50,750. Next k = 50,751.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    scan = parser.add_mutually_exclusive_group()
    scan.add_argument("--scan", type=Path, help="regenerate opposite sides with scan_factors.c")
    scan.add_argument("--scan-rows", type=Path, help="reuse a complete saved --all scan")
    parser.add_argument("--rough", type=Path, help="regenerate 39 two-sided runs with scan_factors.c")
    parser.add_argument("--powers", type=Path, help="recompute 21 new powers with pell_lift.c")
    options = parser.parse_args()
    ks = all_k()
    check_indices(ks)
    unresolved = witnesses(ks, options.scan, options.scan_rows)
    extra = extended_scan(options.rough)
    require(set(extra).issubset(unresolved[:99]), "overlap")
    print(f"No recurrence hit at {5703+len(extra):,} pairs.")
    check_powers(ks, unresolved, options.powers)


if __name__ == "__main__":
    main()
