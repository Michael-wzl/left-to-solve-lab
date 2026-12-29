#!/usr/bin/env python3
"""Replay the small-prime products, projected powers, and whole-period bounds."""
import argparse
import subprocess
from math import gcd, lcm, prod
from pathlib import Path

from check_integral_candidates import sieve
from check_large_local import exact
from check_norm_seven import DELTA, FACTORS, ONE, all_k, epsilon, pell, power, predict, ratio, require
from check_paired_seven import TAG, runs
from check_period_gap import local_half, table
from check_rank_obstruction import factors

LIMIT = 2_000_000
NEW = (77295, 77925, 78339, 78885)
EXAMPLES = (986719, 47057, 1159423, 1794521, 29, 41, 101, 17, 19, 43, 149, 151,
            140681, 140683, 11, 191671)


def whole_period():
    count = 0
    for n, entries in FACTORS.items():
        zs = sorted(z for z, _ in entries)
        if len(zs) < 2:
            continue
        m = len(zs)
        q = pell(n)[1]
        r = q-epsilon(n)
        orders = [z-epsilon(z) for z in zs]
        # Use the largest possible N permitted by group sizes and N | n*e.
        N = gcd(r//2, lcm(*orders))
        M = r//(2*N)
        require(q == prod(zs) and r == 2*N*M and N % n == 0, n)
        require(prod(orders) % ((2*n)**(m-1)*N) == 0 and (2*n)**(m-1) <= 8*M, n)
        require(prod(orders) != r, n)
        K = 24*m*M
        for i, z in enumerate(zs):
            p = prod(zs[:i])
            v = prod(orders[:i])
            u = prod(orders[i:])
            require(v <= 2*p and 0 < abs(r-p*u)*z <= 3*m*q, n)
            require((v*abs(r-p*u)) % N == 0 and z <= K*p, n)
        require(K*q <= K**(2**m), n)
        count += 1
    print("Whole-period inequalities on", count, "known composite examples.")


def direct(n, A, h):
    # Independent controls use both coordinates throughout and true delta powers.
    q = pell(n)[1]
    e = (q-epsilon(n))//(2*n)
    require(e % A == 0, n)
    w = ratio(3,1,q)
    x,y = power(w,n*A,q)
    g = gcd(q,x-1,y)
    u,v = power(w,A,q)
    i,j = power(DELTA,h,q)
    good = gcd(q,u-i,v-j)
    require(g % good == 0, n)
    fmt = lambda t: 'Q' if t == q else str(t)
    return f"{n} {A.bit_length()} {x%TAG} {y%TAG} {fmt(g)} {fmt(good)}"


def verify_example(n, g, good, A, h):
    z,q = next(tuple(map(int,line.split()[2:])) for line in table("gap-pairs")
               if int(line.split()[1]) == n)
    require(g == str(z*q) and good == '1', n)
    for p in (z,q):
        require(local_half(n,p), (n,p))
        w = ratio(3,1,p)
        phase = power(w,A,p)
        require(power(phase,n,p)==ONE and phase != power(DELTA,h,p), (n,p))
    if n == 986719:
        # A period longer than the index, with four small prime divisors.
        T = 2*29*41*1129
        require(A%T == 0 and q == 2649105675877 and T>n, n)
        w = ratio(3,1,q)
        require(power(w,n*T,q) == ONE and all(power(w,n*(T//p),q) != ONE
                    for p,_ in factors(T)), "exact order")
        # Independent proof of the ratio by incompatible exponents at z and q.
        for p,i in ((z,240993), (q,767893)):
            require(power(ratio(3,1,p),T,p)==power((3,2),2*i,p), p)
        require(gcd(2*(767893-240993),n)==1, n)


def smooth_tests(remaining, binary, quick):
    ns = [2*k+i for k in remaining if k<=200000 for i in (-1,1)]
    require(len(ns)==340 and ns[:2]==[154589,154591] and ns[-1]==397591, "sample")
    full = ns+list(EXAMPLES)
    data = sieve(full,LIMIT)
    rows = table("combined-orders")
    require(len(rows)==len(full)==len(set(full)), "row count")
    inputs, controls, buckets = [], [], []
    for n, row in zip(full,rows):
        C,j,e = predict(n)
        require(C and e and len(set(p for p,_ in data[n]))==len(data[n]), n)
        A = prod(v for p,v in data[n])
        h = A*j*pow(e,-1,n)%n
        entry = f"{n} {A} {h}"
        inputs.append(entry)
        i,L,x,y,g,good = row.split()
        require((int(i),int(L))==(n,A.bit_length()) and 0<=int(x)<TAG and 0<=int(y)<TAG, row)
        if n in ns:
            require((g,good)==("1","1"), n)
            buckets.append((n,A))
        if n in EXAMPLES[:4]:
            verify_example(n,g,good,A,h)
        if n < 200:
            require(row == direct(n,A,h), (n,"direct"))
            controls.append((entry,row))
    require(all(row.split()[-2:]==["Q","Q"] for row in rows if int(row.split()[0]) in (11,29,41)),
            "passing controls")
    require(max((a.bit_length(),n) for n,a in buckets)==(997,167441)
            and min(a.bit_length() for n,a in buckets)==4, "sizes")
    require(sum(a>n for n,a in buckets)==334 and sum(a>n*n for n,a in buckets)==327, "products")
    require(sum(a>n*n and b>m*m for (n,a),(m,b) in zip(buckets[::2],buckets[1::2]))==157,
            "large on both sides")
    if quick or binary:
        require(runs(quick or binary, [], [v for v,r in controls]) == [r for v,r in controls],
                "C/Python comparison")
        # A wrong Pell exponent must actually change J. Dropping a power of
        # 3 leaves an integral divisor of e but must fail the primorial check.
        check = quick or binary
        n, A, h = map(int, next(v.split() for v,r in controls if v.startswith("29 ")))
        require(2*h > n and A%3 == 0, "control parameters")
        changed = direct(n,A,h-1)
        require(changed.endswith(" Q 1") and runs(check, [], [f"{n} {A} {h-1}"]) == [changed],
                "wrong projection")
        invalid = subprocess.run([check.resolve()],input=f"{n} {A//3} {h}\n",
                                 capture_output=True,text=True)
        require(invalid.returncode == 1 and not invalid.stdout, "incomplete smooth part")
    if binary:
        require(runs(binary, [], inputs)==rows, "GMP smooth-part and projected-power replay")
    print(len(controls), "direct controls. 340 sides, 327 products above n^2, four local disagreements.")
    print("Large smooth diagnostics:", "recomputed" if binary else "read from disk")


def coverage(binary):
    ks=all_k()
    prior=list(map(int,table("long-remaining")))
    require(len(ks)==7369 and prior==sorted(set(prior)) and set(prior)<=ks and len(prior)==1192,
            "old list")
    require([int(r.split()[0]) for r in table("large-half")]==[2*k-1 for k in prior[:4]],
            "earlier four")
    remaining=prior[4:]
    require(tuple(remaining[:4])==NEW, "new indices")
    rows=table("combined-half")
    ns=[2*k-1 for k in NEW]
    require([int(r.split()[0]) for r in rows]==ns, ns)
    for row in rows:
        n,bits,x,y,status=row.split()
        require(int(bits)==exact(int(n))[1].bit_length() and status=="none-pass"
                and 0<=int(x)<TAG and 0<=int(y)<TAG, row)
    if binary:
        require(runs(binary,["--half"],ns)==rows,"full-power replay")
    left=remaining[4:]
    require(len(left)==1184 and left[0]==79071 and sum(k<left[0] for k in ks)==881, "new range")
    require(sum(k%12==3 for k in left)==591 and sum(k%12==9 for k in left)==593, "classes")
    print("Four lower half powers:", "recomputed" if binary else "read from disk")
    print("6185 / 7369, including 881 through k=79070. 1184 remain starting at 79071.")
    return remaining


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", type=Path, help="compiled check_combined_orders.c, small cases")
    parser.add_argument("--smooth", type=Path, help="compiled check_combined_orders.c, all cases")
    parser.add_argument("--half", type=Path, help="compiled check_large_local.c, four full powers")
    args=parser.parse_args()
    whole_period()
    remaining=coverage(args.half)
    smooth_tests(remaining,args.smooth,args.controls)


if __name__ == "__main__":
    main()
