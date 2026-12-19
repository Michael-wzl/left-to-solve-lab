#!/usr/bin/env python3
"""Check the period bound, adjusted-order obstruction and coverage in order-seven.md."""
import argparse
from collections import defaultdict
from math import gcd, prod
from pathlib import Path

from check_coverage import EXTRA, build_rows
from check_norm_seven import DELTA, ONE, all_k, epsilon, local, pell_mod, power, predict, ratio, require
from check_paired_seven import (HERE, LEFT, TAG, adjusted, adjusted_exponent, check_tags,
                                obstruction, runs, strip, triples)

LENGTH = 840
MOD = 8*prod([3, 5, 11, 13, 19, 29, 31, 41, 71, 113, 281, 337, 3361])
BOUND = 2_000_000
EXAMPLE = 23529
NEW = [50751, 51921, 53061, 53331, 54249]


def forms():
    """Exhaust all positive coprime U,V with UV <= BOUND. Work with exact integers."""
    require(pell_mod(LENGTH, 49*MOD) == ONE and pow(7, LENGTH, MOD) == 1, "periods")
    require(49*MOD*2*BOUND+MOD+BOUND**2 < 2**106, "C arithmetic bound")
    require(pell_mod(17, 4**17) == (1607521, 1136689), "first index")
    A20, P20 = pell_mod(20, 4**20)
    require(2*P20**2 > (7**9-A20)**2 and 3*7**6 < 10**6, "linear bound")
    residues = defaultdict(list)
    # Generate the admissible n classes starting at the twin centres.
    for k in range(3, LENGTH//2, 6):
        p, q = 2*k-1, 2*k+1
        if gcd(p*q, LENGTH) != 1:
            continue
        for n in [p, q]:
            A = pell_mod(n, 49*MOD)[0]
            residues[A % 49].append((n, A % MOD))
    require(sum(map(len, residues.values())) == 60, "index classes")
    powers = {(r, r*pow(7, i, MOD) % MOD) for i in range(LENGTH) for r in [1, 2]}
    require(len(powers) == 1680, "power classes")
    # Control outside the twin classes. At n=1, U=5,V=4 gives 49 exactly.
    require((1, (5*5-4*4+2*5*4) % MOD) in powers and 1 not in
            [n for entries in residues.values() for n, A in entries], "positive control")
    possible = {}
    for u in range(49):
        for v in range(49):
            if u*v % 7:
                key = (v*v-u*u)*pow(2*u*v, -1, 49) % 49
                possible[u, v] = residues[key]
    count = 0
    for U in range(1, BOUND+1):
        if U % 7 == 0:
            continue
        for V in range(1, BOUND//U+1):
            classes = possible.get((U % 49, V % 49))
            if not classes or gcd(U, V) != 1:
                continue
            r, f, t = 1 + U*V % 2, U*U-V*V, 2*U*V
            for n, A in classes:
                count += 1
                if (r, (f+t*A) % MOD) in powers:
                    raise ValueError(("surviving form", n, U, V, r))
    require(count == 42_651_432, count)
    print(f"No small form in {count:,} comparisons after the filters modulo 49 and coprimality.")


def local_outcome(k, n, z):
    """Decide local H and test the predicted phase at the reduced time."""
    S = z-epsilon(z)
    require(S % (2*n) == 0, (n, z))
    # e modulo S suffices for H and for d = gcd(e,S/n).
    e, rem = divmod((pell_mod(n, 2*n*S)[1]-epsilon(n)) % (2*n*S), 2*n)
    require(not rem, (n, z))
    w = ratio(3, 1, z)
    passed = power(w, n*e, z) == ONE
    if not passed:
        return None
    d = gcd(e, S//n)
    require(power(w, n*d, z) == ONE, (n, z, d))
    # Recompute e/d modulo n, including any factor of n in d.
    modulus = 2*n*n*d
    v, rem = divmod((pell_mod(n, modulus)[1]-epsilon(n)) % modulus, 2*n*d)
    require(rem == 0, (k, n, z, d))
    j = predict(n)[1]
    x = power(w, d, z)
    require(j != 0 and power(x, v, z) != power(DELTA, j, z), (n, z, "projection"))
    h = j*pow(v, -1, n) % n if v else None
    if h is not None:
        require(x != power(DELTA, h, z), (k, n, z, "shorter power"))
    return d, h


def controls():
    # Here the local half-powers pass on both sides, but the order
    # obstruction can be read at exponents 46 and 1.
    p, q = 2*EXAMPLE-1, 2*EXAMPLE+1
    require(adjusted_exponent(p, q) == (1, 1581757982), "joint exponent")
    examples = [(p, 2164621, 46, 4131, (1439600, 2020139), (1645350, 100143)),
                (q, 94117, 1, 40191, (67228, 53782), (38582, 9533))]
    for n, z, d, h, x, y in examples:
        obstruction(EXAMPLE, n, z)
        require(local_outcome(EXAMPLE, n, z) == (d, h), (n, z))
        require(power(ratio(3, 1, z), d, z) == x and power(DELTA, h, z) == y, (n, z, d, h))
    # Independent successful controls, including 13 | e_13.
    for n in [11, 13, 29]:
        Q = pell_mod(n, 4**n)[1]
        e = (Q-epsilon(n))//(2*n)
        w = ratio(3, 1, Q)
        require(power(w, n*e, Q) == ONE and power(w, e, Q) == power(DELTA, predict(n)[1], Q), n)
    require(137*8297 == pell_mod(17, 4**17)[1], 17)
    require(gcd(136,8296) == 2*17*4, "semiprime")
    require(power(ratio(3, 1, 137), 17*4, 137) == ONE, 137)


def extended(ks, powered, scan):
    extended = triples((HERE/"order-factors.txt").read_text().splitlines())
    target = sorted(powered[:60]+LEFT[71:])
    require(len(target) == len(set(target)) == 1627, "new scan")
    targets = set(target)
    if scan:
        lines = runs(scan, [str(2**23), str(2**27), "--all"], target)
        require(sorted(triples(lines)) == extended, "new scan replay")
    require(len(extended) == len(set(extended)) == 294, "new rows")
    for k, n, z in extended:
        require(k in targets and k in ks and n in [2*k-1, 2*k+1], (k, n))
        require(2**23*n+1 < z <= 2**27*n+1, (n, z))
        obstruction(k, n, z)
        require(local_outcome(k, n, z) is None, (k, n, z, "extra half power"))
    extra = {k for k, n, z in extended}
    require(len(extra) == 270 and len(extra.intersection(LEFT[71:])) == 258, "increment")
    print("294 additional witnesses at 270 pairs. 258 pairs are new to the coverage.")
    return extended


def local_sample(ks, lines, wide):
    """Replay the comparison on the full pre-existing small-prime sample."""
    rows = triples(lines)
    require(len(set(rows)) == len(rows) == 10795, "sample")
    seen, failed = defaultdict(set), set()
    total, passing = 0, 0
    for k, n, z in rows+EXTRA+wide:
        require(k in ks and n in [2*k-1, 2*k+1], (k, n, z))
        if local(n, z) is None:
            continue
        W = adjusted(2*k-1, 2*k+1, z)
        require(power(W, strip(z-epsilon(z), n), z) != ONE, (n, z, "order"))
        seen[k].add(n)
        total += 1
        if local_outcome(k, n, z) is None:
            failed.add(k)
        else:
            passing += 1
    both = sorted(k for k in set(seen)-failed if len(seen[k]) == 2)
    require((total, passing, len(seen), len(set(seen)-failed), len(both), both[0]) ==
            (10778, 2075, 5717, 561, 39, EXAMPLE), "sample counts")
    print("2,075 passing local H checks. All sampled checks pass at 561 pairs, 39 with both sides sampled.")


def coverage(scan, saved):
    ks, base = all_k(), build_rows()
    require(set(base) == ks and len(ks) == 7369, "twin indices")
    require(all(predict(n)[1] for k in ks for n in (2*k-1,2*k+1)), "zero target")
    first = [(k, n, z) for k, (n,z) in base.items() if z]
    second = triples((HERE/"paired-opposite.txt").read_text().splitlines())
    wide = [row for row in triples((HERE/"paired-scan.txt").read_text().splitlines()) if row[2]]
    for row in first+second+wide:
        obstruction(*row)
    old = first+second+wide
    require(len({k for k,n,z in old}) == 5717, "previous order count")
    prior = (HERE/"norm-seven-powers.txt").read_text().splitlines()
    prior += (HERE/"paired-powers.txt").read_text().splitlines()
    powered = [(check_tags(line)+1)//2 for line in prior]
    require(len(powered) == 99 and powered == sorted(ks-{k for k,n,z in first})[:99], "powers")
    if scan or saved:
        sample = runs(scan, ["0", str(2**23), "--all"], sorted(ks)) if scan else saved.read_text().splitlines()
        local_sample(ks, sample, wide)
    all_rows = old+extended(ks, powered, scan)
    sides = defaultdict(set)
    for k, n, z in all_rows:
        sides[k].add(n)
    require(len(sides) == 5987 and sum(len(v) == 2 for v in sides.values()) == 2058, "sides")
    print("Index divides the adjusted order at 5,987 pairs, both indices at 2,058.")
    return ks, set(sides).union(powered)


def full_halves(ks, covered, binary):
    """Check saved diagnostics, with optional full GMP recomputation."""
    lines = (HERE/"order-half.txt").read_text().splitlines()
    ns = [2*EXAMPLE-1, 2*EXAMPLE+1]+[2*k-1 for k in NEW]
    require([int(row.split()[0]) for row in lines] == ns, "half-power indices")
    for line in lines:
        n, bits, x, y, status = line.split()
        n, bits, x, y = map(int, (n, bits, x, y))
        Q = pell_mod(n, 1 << (2*n))[1]
        require(Q.bit_length() == bits and status == "failure" and
                0 <= x < TAG and 0 < y < TAG, line)
    require([line.split()[2:4] for line in lines[:2]] ==
            [["926322496", "305864303"], ["151240356", "768148770"]], "direct squaring")
    if binary:
        small = [5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 103]
        expected = []
        for n in small:
            Q = pell_mod(n, 4**n)[1]
            x, y = power(ratio(3, 1, Q), (Q-epsilon(n))//2, Q)
            state = "pass" if (x,y) == ONE else "failure"
            expected.append(f"{n} {Q.bit_length()} {x%TAG} {y%TAG} {state}")
        require(runs(binary, ["--half"], small+ns) == expected+lines, "half-power replay")
    require(len(covered) == 6060 and sorted(ks-covered)[:5] == NEW, "new coverage")
    covered.update(NEW)
    left = list(map(int, (HERE/"order-remaining.txt").read_text().split()))
    require(len(covered) == 6065 and sorted(ks-covered) == left and len(left) == 1304 and
            left[0] == 54831 and sum(k < 54831 for k in ks) == 641, "remaining cases")
    print(f"Seven {'recomputed' if binary else 'recorded'} full half powers fail.")
    print("6,065 pairs excluded, including all 641 through k = 54,830. Next k = 54,831.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--forms-only", action="store_true", help="only the uniform finite proof")
    parser.add_argument("--half", type=Path, help="rebuild seven full half powers with pell_lift.c")
    sample = parser.add_mutually_exclusive_group()
    sample.add_argument("--scan", type=Path, help="repeat the two multiplier ranges with scan_factors.c")
    sample.add_argument("--scan-rows", type=Path, help="reuse raw rows from the first --all search")
    args = parser.parse_args()
    forms()
    if args.forms_only:
        return
    controls()
    ks, covered = coverage(args.scan, args.scan_rows)
    full_halves(ks, covered, args.half)


if __name__ == "__main__":
    main()
