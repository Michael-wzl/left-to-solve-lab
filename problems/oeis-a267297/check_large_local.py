#!/usr/bin/env python3
"""Replay the large-local-order notes. Optional GMP replays read no factorizations."""
import argparse
from math import gcd, lcm, prod
from pathlib import Path

from check_norm_seven import (DELTA, ONE, all_k, epsilon, local, pell, pell_mod,
                             power, predict, prime, ratio, require)
from check_paired_seven import TAG, runs
from check_pell_lift import mul
from check_period_gap import line, table

NEW = (72801, 74709, 75525, 76221)
CONTROLS = (5, 11, 13, 17, 19, 29, 31, 41, 43, 47, 149, 151, 5501, 5503)


def exact(n):
    # Both positive coefficients of alpha^n are less than 4^n.
    return pell_mod(n, 1 << (2*n))


def parameters(n, k):
    t = n-2*k
    u = k//3
    a, b = exact(u)
    e = epsilon(n)
    Q = exact(n)[1]
    D = 4*a*a+2+e
    W = t*4*a*b
    U = (e*D-3+e*W)//2
    require(3*u == k and u % 2 and abs(t) == 1 and D >= 197, k)
    require(2*W*W-D*D == -2*e*D-3 and e*Q == 1+D*(D*U-W), n)
    require(7*abs(W) <= 5*D and Q < D**3 < 8*Q, n)
    v = (k+t)//2
    A, P = exact(v)
    if e == 1:
        pieces = [a, D, 2*P, A]
    else:
        require(v % 2 == 1, v)
        pieces = [b, D, 2*P-1, 2*P+1]
    require(2*prod(pieces) == Q-e, n)
    for i, x in enumerate(pieces):
        require(gcd(x, prod(pieces[:i])) == 1, (n,i))
        if i != 1:
            require(x**18 < (2**18)*D**17, (n,i))
    return Q, e, D, W, U


def check_split(n, k, z):
    Q, e, D, W, U = parameters(n,k)
    H, rem = divmod(Q,z)
    require(not rem and min(z,H) >= 5, (k,n,z))
    for s in (1,-1):
        g = gcd(D,z-s)
        r = D//g
        require((e*s*H-1) % g == 0 and r%2, n)
        X,Y = sorted(((s*z-1)//g, (e*s*H-1)//g), key=abs)
        h = r*r*U-X*Y
        require(1 <= abs(X) <= abs(Y) and abs(X*Y) <= 2*r*r*D, n)
        require(h*D == r*r*W+r*(X+Y), n)
        require(abs(X) <= 24*r**5 and abs(X*h) <= abs(X)*r*r+4*r**3, n)
        A, B, C = 2*X*h-e*r**3, r*r*(e*r+2*X), r*(2*X*X-3*r*r-2*h)
        require(A*D-B*W == C and B%2, n)
        require(abs(A) <= 57*r**7 and abs(B) <= 49*r**7 and abs(C) <= 1165*r**11, n)
        require(D <= 2*(abs(A)+abs(B))*abs(C)+3*B*B < (2*r)**18, n)
        require(g**18 < (2**18)*D**17, n)


def parameters_check(ks):
    sides = [(k,n) for k in sorted(ks) if k<=12000 for n in (2*k-1,2*k+1)]
    for k,n in sides:
        parameters(n,k)
    count = 0
    for row in table("gap-pairs"):
        k,n,z1,z2 = map(int,row.split())
        if k<=12000:
            for z in [z1,z2]:
                check_split(n,k,z)
                count += 1
    require(len(sides)==412 and count==202, (len(sides),count))
    print("Parameter and four-factor identities at",len(sides),"indices.")
    print("Both signs checked at",count,"proper divisors.")


def finite_certificates():
    for n,v,dist,cap in [(29,269,909,367), (41,4663,45820,23897)]:
        Q = pell(n)[1]
        e = epsilon(n)
        E = (Q-e)//(2*n)
        L = 2*n*v
        require(prime(n) and prime(v) and (Q-e)%L == 0 and v%2 == 1, n)
        h = ((e*Q-1)//L) % L
        require(min(h,L-h) == dist and (2*Q)//(L*L)+1 == cap < dist, n)
        w = ratio(3,1,Q)
        require(power(w,n*E,Q) == ONE and power(w,n*(E//v),Q) != ONE, n)
        print(n,"half passes, deleting",v,"breaks it. Distance",dist,">",cap)


def example():
    p, q = 105097, 948281
    n = 151
    m = lcm(local(n,p), local(n,q))
    require(m == 54636, m)
    for z,b in [(p,45),(q,54)]:
        require(power(ratio(3,1,z),2*m,z) == power(DELTA,2*b,z), z)
    require(m%151 and prime(151), m)
    n,z = 191671,75438042767189
    require(local(n,z)>8*n, n)
    C,j,e = predict(n)
    h,X = line(n,z)
    require(C and e and h<=1 and X != power(DELTA,j*pow(e,-1,n)%n,z), n)
    print("Larger ratios at 151 and 191671 independently rechecked.")


def direct(n):
    """Both coordinates, all times, and the upper-half product independent of C."""
    Q = pell(n)[1]
    w = ratio(3,1,Q)
    step = power(w,2*n,Q)
    u, total, all_times = ONE, 1, True
    for a in range(1,n+1):
        u = mul(u,step,Q)
        if gcd(Q,u[0]-1,u[1]) != 1:
            all_times = False
        if a>n//2:
            total = total*(u[0]-1) % Q
    require(all_times == (gcd(total,Q)==1),n)
    value = "all-long" if all_times else "short-present"
    outcome = f"{n} {Q.bit_length()} {u[0]%TAG} {total%TAG} {value}"
    x,y = power(w,(Q-epsilon(n))//2,Q)
    g = gcd(Q,x-1,y)
    require((gcd(Q,x-1)==1) == (g==1),n)
    status = "none-pass" if g==1 else ("full-pass" if g==Q else "partial")
    return outcome, f"{n} {Q.bit_length()} {x%TAG} {y%TAG} {status}"


def controls(binary):
    data = [direct(n) for n in CONTROLS]
    for pos,option in enumerate(["--large","--half"]):
        expected = [row[pos] for row in data]
        if binary:
            require(runs(binary,[option],CONTROLS)==expected,option)
    require(all(data[i][0].endswith("all-long") and data[i][1].endswith("none-pass")
                for i in range(-4,0)), "two smaller pairs")
    print("Both-coordinate controls:",len(data), "GMP comparison:",bool(binary))


def logs(ks,binary):
    long_ns = [2*k+t for k in (*NEW,95835) for t in (-1,1)]
    half_ns = [2*k-1 for k in NEW]
    for option,ns,status,name in [("--large",long_ns,"all-long","large-local"),
                                  ("--half",half_ns,"none-pass","large-half")]:
        data = table(name)
        require([int(line.split()[0]) for line in data]==ns,name)
        for row in data:
            n,bits,x,y,msg = row.split()
            n,bits,x,y = map(int,(n,bits,x,y))
            require(prime(n) and exact(n)[1].bit_length()==bits and
                    0<=x<TAG and 0<=y<TAG and msg==status,row)
        if binary:
            require(runs(binary,[option],ns)==data,option)
        print(option,len(ns),"records", "recomputed" if binary else "read from diagnostics")
    prev = list(map(int,table("long-remaining")))
    require(len(ks)==7369 and set(prev)<=ks and len(prev)==len(set(prev))==1192
            and prev==sorted(prev) and set(NEW)==set(prev[:4]), "input")
    rem = prev[4:]
    require(95835 in ks and 95835 not in prev and len(rem)==1188 and rem[0]==77295
            and sum(k<77295 for k in ks)==862,"new coverage")
    require(sum(k%12==3 for k in rem)==593 and
            min(k for k in rem if k%12==9)==77925,"classes")
    print("6,181 excluded. All 862 pairs through k=77294. 1,188 remain from k=77295.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls",type=Path,help="check the compiled GMP program at small indices")
    parser.add_argument("--recompute",type=Path,help="recompute all 14 long records too (slow)")
    args = parser.parse_args()
    ks = all_k()
    parameters_check(ks)
    finite_certificates()
    example()
    controls(args.controls or args.recompute)
    logs(ks,args.recompute)


if __name__=="__main__":
    main()
