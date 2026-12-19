#!/usr/bin/env python3
"""Check two-divisor period witnesses and the single-divisor extension."""
import argparse
from collections import Counter
from math import gcd, prod
from pathlib import Path

from check_coverage import build_rows
from check_norm_seven import DELTA, ONE, all_k, epsilon, local, pell_mod, power, predict, ratio, require
from check_paired_seven import HERE, TAG, check_tags, obstruction, runs, strip, triples
from check_pell_lift import mul, pell


def line(n, z):
    """Return the n-adic valuation of the order, and the normalized n-th root."""
    require(local(n, z) is not None, (n, z, "prime factor"))
    T = z-epsilon(z)
    u = strip(T, n)
    x = power(ratio(3, 1, z), u, z)
    h, last = 0, ONE
    while x != ONE:
        last, x = x, power(x, n, z)
        h += 1
        require(T % n**h == 0, (n, z, h))
    return h, power(last, pow(u, -1, n), z)


def local_half(n, z):
    T = z-epsilon(z)
    e, rem = divmod((pell_mod(n, 2*n*T)[1]-epsilon(n)) % (2*n*T), 2*n)
    require(not rem, n)
    return power(ratio(3, 1, z), n*e, z) == ONE


def discrepancy(n, z, sign):
    """A signed term in the vanishing sum. All sampled pair factors occur once."""
    require(pell_mod(n, z*z)[1] % (z*z) != 0, (n, z, "multiplicity"))
    S = z-epsilon(z)
    C, target, e = predict(n)
    a = S//n
    w = ratio(3, 1, z)
    t = mul(power(w, a*e, z), power(DELTA, -a*target % n, z), z)
    require(C and t != ONE and power(t, n, z) == ONE, (n, z, "discrepancy"))
    return power(t, (sign*epsilon(z)) % n, z)


def pair_checks(ks, binary):
    rows = triples((HERE/"gap-pairs.txt").read_text().splitlines())
    require(rows == sorted(set(rows)) and len(rows) == len({n for k, n, z, y in rows}) == 2423,
            "pair data")
    tests, labels = [], []
    # Positive and negative controls, including a common hit at the last index.
    for i, j in [(0, 0), (16, 16), (5, 6), (5, 12)]:
        tests.append((17, 137, *power(DELTA, i, 137), 8297, *power(DELTA, j, 8297)))
        labels.append("17 common" if i == j else "17 different")
    heights, passing, gaps = Counter(), set(), {}
    for k, n, z, y in rows:
        require(k in ks and n in (2*k-1, 2*k+1) and z < y < 2**60, (k, n, z, y))
        h, X = line(n, z)
        j, Y = line(n, y)
        heights[h, j] += 1
        if local_half(n, z) and local_half(n, y):
            passing.add(n)
        if h == j:
            require(h > 0, n)
            tests.append((n, z, *X, y, *Y))
            labels.append(f"{n} common" if n == 9629 else f"{n} different")
        if n == 9629:
            require((z, y) == (57773, 239492489) and
                    (X, Y) == (power(DELTA, 5745, z), power(DELTA, 5745, y)), n)
            require((-(z+1)//n % n, (y-1)//n % n) == (n-6, 5614), n)
            C, target, e = predict(n)
            require((C, target, e) == (6149, 1740, 8596) and target*pow(e, -1, n) % n == 8052, n)
        else:
            gaps[n] = k
        if n == 47057:
            require((z, y) == (2164621, 4423357) and (X, Y) ==
                    ((1855391, 618464), (2591334, 1802958)), n)
        if n == 19:
            require((h, j) == (1, 2), n)
        if n == 31:
            require(z == 61 and predict(n) == (22, 11, 0) and
                    (pell_mod(n, 2*n**3)[1]-epsilon(n))//(2*n) == n, n)
        # The signed terms cancel iff one equals the negative of the other
        # as exponents of delta. Check by the same recurrence as above.
        tests.append((n, z, *discrepancy(n, z, 1), y, *discrepancy(n, y, -1)))
        labels.append(f"{n} common" if k == 9 else f"{n} different")
    require(heights == {(1, 1): 2422, (1, 2): 1}, heights)
    require(len(passing) == 74 and {31, 47057} <= passing <= gaps.keys(), "local half passes")
    require(len(gaps) == 2422 and len(set(gaps.values())) == 2219, "gap counts")
    require(local(47059, 94117) is not None and local_half(47059, 94117), "opposite")
    if binary:
        actual = runs(binary, [], [" ".join(map(str, row)) for row in tests])
        require(len(actual) == len(labels), "row count")
        bad = [(t, got, want) for t, got, want in zip(tests, actual, labels) if got != want]
        require(not bad, bad[:5])
    print("2,423 comparisons including one agreement. 74 with two local H passes.",
          "Pell comparisons replayed." if binary else "Pell comparisons skipped. Pass --pairs to replay.")
    print("2,421 nonzero partial sums." if binary else "Partial sums skipped.")
    return gaps


def rational_examples():
    """Realize two patterns with one rational input per pattern, shared across 17 and 19."""
    mod = 7*(17*19)**2
    factors = [(17, 137, 12), (17, 8297, 3673), (19, 37, 9), (19, 179057, 42604)]
    for phases, common in [([15, 15, 3, 3], True), ([1, 13, 3, 4], False)]:
        A, B, modulus = 1, 0, mod
        sums = Counter()
        for (n, z, root), a in zip(factors, phases):
            require(local(n,z) is not None and root**2 % z == 7 and 0 < a < n, z)
            xi = mul((root, 0), power(DELTA, a*pow(2, -1, n) % n, z), z)
            t = pow(7, -1, z)
            x, y = mul(xi, (3*t, -t), z)
            require((x*x-2*y*y) % z == 1, z)
            u, v = (0, 1) if (x, y) == (z-1, 0) else (1+x, y)
            require(ratio(u, v, z) == (x, y), z)
            A += modulus*((u-A)*pow(modulus, -1, z) % z)
            B += modulus*((v-B)*pow(modulus, -1, z) % z)
            modulus *= z
            sums[n] += epsilon(z)*a*((z-epsilon(z))//n)
        # gamma * (A+B theta)/(A-B theta) = (X+Y theta)/D
        D = A*A-2*B*B
        X, Y = 3*(A*A+2*B*B)+4*A*B, A*A+2*B*B+6*A*B
        require(X*X-2*Y*Y == 7*D*D and gcd(D, modulus) == 1, "norm")
        require((X-3*D) % mod == (Y-D) % mod == 0 and (X % D or Y % D), "congruences")
        for (n, z, root), a in zip(factors, phases):
            require(ratio(X, Y, z) == power(DELTA, a, z), (z, a))
        for n in (17, 19):
            Q = pell(n)[1]
            require(prod(z for i, z, _ in factors if i == n) == Q, n)
            w = ratio(X, Y, Q)
            require(sums[n] % n == predict(n)[0] and power(w, n, Q) == ONE, n)
            require(power(w, (Q-epsilon(n))//2, Q) == ONE, n)
            units = {power((3, 2), i, Q) for i in range(2*n)}
            require((w in units) == common, (n, common))
        print(f"Rational control {phases}, v = {A} + {B} theta.")


def table(name):
    return (HERE/(name+".txt")).read_text().splitlines()


def half_rows(name):
    rows = table(name)
    cases = set()
    for row in rows:
        n, bits, x, y, status = row.split()
        n, bits, x, y = map(int, (n, bits, x, y))
        Q = pell_mod(n, 1 << (2*n))[1]
        require(bits == Q.bit_length() and status == "failure" and
                0 <= x < TAG and 0 < y < TAG, row)
        cases.add(n//2 + (n % 4 == 1))
    return cases


def coverage(ks, gaps, halves):
    base = build_rows()
    require(set(base) == ks and len(ks) == 7369, "twin pairs through one million")
    ns = {n for k in ks for n in (2*k-1, 2*k+1)}
    require(all(predict(n)[0] for n in ns) and [n for n in ns if not predict(n)[2]] == [31],
            "character cases")
    prior = [(k, n, z) for k, (n, z) in base.items() if z]
    for name in ("paired-opposite", "paired-scan", "order-factors"):
        prior.extend(row for row in triples(table(name)) if row[2])
    extras = triples(table("gap-factors"))
    previous = list(map(int, table("order-remaining")))[10:]
    require(len(previous) == 1294 and len(extras) == len({k for k,n,z in extras}) == 44,
            "new witnesses")
    for k, n, z in extras:
        require(k in previous and 2**27*n+1 < z <= 2**28*n+1 and not local_half(n, z),
                ("new factor", k, n, z))
    # The other index at the unique common pair of normalized roots.
    more = [(4815, 9631, z) for z in (132922593217, 11611544978533)]
    direct = {}
    for k, n, z in prior+extras+more:
        require(k in ks and (z-epsilon(z)) % (n*n) != 0, (n, z))
        obstruction(k, n, z)
        # Independently compare with the normalized phase in the ordinary case.
        h, X = line(n, z)
        C, target, e = predict(n)
        require(C != 0, n)
        if e:
            require(h <= 1 and X != power(DELTA, target*pow(e, -1, n) % n, z), (k, n, z))
        else:
            require(n == 31 and h <= 1, n)
        direct[n] = k
    require(gaps.items() <= direct.items(), "two-divisor overlap")
    covered = set(direct.values())
    require((len(direct), len(covered)) == (8090, 6031), "single-divisor totals")
    print("8,090 indices at 6,031 pairs, including both sides at 2,059 pairs.")
    old = table("norm-seven-powers")+table("paired-powers")
    powered = {(check_tags(row)+1)//2 for row in old}
    require(len(powered) == 99, "prior power count")
    covered.update(powered | half_rows("order-half") | half_rows("short-half"))
    require(covered <= ks and len(covered) == 6119 and
            sorted(ks-covered) == sorted(set(previous)-{k for k,n,z in extras}), "old coverage")
    cases = sorted(k for k in ks-covered if k <= 65000)
    ns = [2*k-1 for k in cases]
    logs = table("gap-half")
    require(len(ns) == 8 and [int(l.split()[0]) for l in logs] == ns and
            set(cases) == half_rows("gap-half"), "new powers")
    require(logs[0] == "120689 153461 884452186 24496354 failure", "independent squaring")
    if halves:
        require(runs(halves, ["--half"], ns) == logs, "new half powers")
    covered.update(cases)
    left = list(map(int, table("gap-remaining")))
    require(len(covered) == 6127 and sorted(ks-covered) == left and len(left) == 1242 and
            left[0] == 65421 and sum(k < left[0] for k in ks) == 749, "remaining")
    print("Eight new half powers", "recomputed." if halves else "read from the saved diagnostics.")
    print("6,127 combined exclusions, including 749 through k=65,420. 1,242 remain.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=Path, help="run the compiled check_gap_pair.c")
    parser.add_argument("--half", type=Path, help="recompute eight half powers with pell_lift.c")
    args = parser.parse_args()
    ks = all_k()
    rational_examples()
    gaps = pair_checks(ks, args.pairs)
    coverage(ks, gaps, args.half)


if __name__ == "__main__":
    main()
