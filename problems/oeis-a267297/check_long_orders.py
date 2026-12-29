#!/usr/bin/env python3
"""Check the long signed periods, two-factor example and numerical exclusions."""
import argparse
from math import gcd, isqrt
from pathlib import Path

from check_norm_seven import (DELTA, ONE, all_k, epsilon, local, pell, pell_mod,
                              power, predict, prime, ratio, require)
from check_paired_seven import runs, triples
from check_pell_lift import mul
from check_period_gap import half_rows, line, local_half, table
from check_rank_obstruction import factors
from check_short_period import check_rows


def example():
    k, n = 493359, 986719
    p, q = 1973437, 2649105675877
    m = 1342381
    require(k in all_k() and n == 2*k+1 and q+1 == 2*n*m and p+1 == 2*n, n)
    require(local(n,p) == 1 and local(n,q) == m and
            local_half(n,p) and local_half(n,q), "two local half powers")
    require(pell_mod(n,4*n*m)[1] == 1 and epsilon(n) == 1, "e divisible by 2m")
    x, y = ratio(3,1,p), ratio(3,1,q)
    require(power(x,n,p) == ONE and power(y,n*m,q) == (q-1,0), n)
    for f in [2,29,41,1129]:
        require(prime(f) and power(y,2*n*m//f,q) != ONE, f)
    require(m == 29*41*1129 and power(y,2*n*m,q) == ONE, "order")
    h1, X = line(n,p)
    h2, Y = line(n,q)
    require(h1 == h2 == 1 and X == (1691519,563840) and
            Y == (113418117248,1661080336097), "normalized powers")
    # Test every common Pell exponent. A simultaneous match would refute the witness.
    u = v = ONE
    for i in range(n):
        require((u,v) != (X,Y), ("unexpected match",i))
        u,v = mul(u,DELTA,p), mul(v,DELTA,q)
    require(u == v == ONE, n)
    print("k=493359: both sampled half powers pass. Common signed period 2684762.")
    print("The two n-primary parts disagree. The ratio on the full modulus is 986719.")


def evidence(half, traces):
    ks = all_k()
    previous = list(map(int,table("integral-remaining")))
    rows = triples(table("long-factors"))
    found = {k for k,n,z in rows}
    require(ks.issuperset(previous) and len(ks) == 7369 and len(previous) == 1235, "range")
    require(found <= set(previous) and len(rows) == len(found) == 41, "new divisors")
    for k,n,z in rows:
        require(n in [2*k-1,2*k+1] and (2**28)*n+1 < z <= (2**29)*n+1, k)
        # local() certifies a prime divisor and the order of w^(2n) modulo it.
        require(local(n,z) > 8*n and not local_half(n,z), ("period and half power",n,z))
        C,j,e = predict(n)
        require(C and e, ("nonzero",n))
        h,X = line(n,z)
        require(h <= 1 and X != power(DELTA,j*pow(e,-1,n)%n,z), (n,z))
        # Independently check the original signed-character discrepancy.
        S = z-epsilon(z)
        require(power(ratio(3,1,z),e*(S//n),z) !=
                power(DELTA,(j*(S//n))%n,z), n)
    require(min(z for k,n,z in rows) == 75438042767189 and
            sum(k%12 == 3 for k in found) == 18, "new split")
    first = [70341,70365]
    ns = [140683,140729]
    logged = table("long-half")
    require(previous[:2] == first and found.isdisjoint(first) and
            [int(row.split()[0]) for row in logged] == ns and
            half_rows("long-half") == set(first), "half-power rows")
    if half:
        require(runs(half,["--half"],ns) == logged, "full half-power reproduction")
    wanted = sorted([4*k-n for k,n,z in rows] + [986717] +
                    [2*k+i for k in first for i in [-1,1]])
    data = table("long-traces")
    check_rows(wanted,data)
    if traces:
        require(runs(traces,["--period"],wanted) == data, "full trace reproduction")
    remaining = list(map(int,table("long-remaining")))
    require(remaining == sorted(set(previous)-found-set(first)) and len(remaining) == 1192
            and remaining[0] == 72801 and sum(k<72801 for k in ks) == 810, "coverage")
    require(sum(k%12 == 3 for k in ks) == 3680 and
            sum(k%12 == 3 for k in remaining) == 593 and
            min(k for k in remaining if k%12 == 3) == 77295, "remaining classes")
    print("41 new larger ratios and 2 other half-power failures. All 43 pairs have s > n on both sides.")
    print("6,177 excluded, 1,192 remain. All 810 pairs through k=72,800 excluded.")
    print("GMP full powers", "recomputed." if half else "read from diagnostics.")
    print("GMP traces", "recomputed." if traces else "read from diagnostics.")


def local_large(n):
    """Prove an implication under the full half power, using the smooth part of e."""
    require(n in [140681,140683], n)
    Q = pell_mod(n,4**n)[1]
    e, rem = divmod(Q-epsilon(n),2*n)
    require(not rem, n)
    # Every odd prime dividing e has rank dividing n-1 or n+1.
    bound = n*n
    small = {2}
    ranks = {t for v in (n-1,n+1) for d in range(1, 1+isqrt(v))
             if v%d == 0 for t in (d,v//d)}
    require(min(t for t in ranks if t>40) >= 3517, n)
    for t in sorted(ranks):
        if t <= 40:
            small.update(p for p,b in factors(pell(t)[1]))
            continue
        # Any omitted odd prime is at least t-1 and occurs as jt +/- 1.
        step=t if t%2==0 else 2*t
        for x in range(step,bound+2,step):
            for p in (x-1,x+1):
                if p>bound or gcd(p, 3*5*7*11*13*17*19*23*29*31*37*41*43) != 1:
                    continue
                if pell_mod(t,p)[1] == 0 and e%p == 0 and prime(p):
                    small.add(p)
    remainder = e
    smooth = {}
    for p in sorted(small):
        if p>bound:
            continue
        while remainder%p == 0:
            remainder //= p
            smooth[p] = smooth.get(p,0)+1
    A = e//remainder
    x,y = power(ratio(3,1,Q), n*A,Q)
    expected = {140681: 31995761406323099160953120868230978459065951932,
                140683: 253227615}
    require(A == expected[n] and gcd(Q,x-1,y) == 1, ("smooth part",n))
    print(n,"smooth part",A,"has no return at any prime divisor.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--half", type=Path, help="pell_lift binary to recompute two full powers")
    parser.add_argument("--traces", type=Path, help="pell_lift binary to recompute 46 trace checks")
    parser.add_argument("--smooth", action="store_true", help="enumerate the Pell ranks for k=70341")
    args = parser.parse_args()
    example()
    evidence(args.half,args.traces)
    if args.smooth:
        for n in [140683,140681]:
            local_large(n)


if __name__ == "__main__":
    main()
