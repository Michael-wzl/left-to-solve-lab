#!/usr/bin/env python3
"""Check integral inputs, prime-denominator examples and the seven new full powers."""
import argparse
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm, prod
from pathlib import Path

from check_norm_seven import (DELTA, ONE, all_k, epsilon, local, pell, pell_mod, power,
                              predict, prime, quotient, ratio, require)
from check_paired_seven import runs, strip
from check_period_gap import half_rows, table
from check_pell_lift import mul
from check_short_period import FACTORS, PERIODS, valuation


def is_certificate(p, factors, root=3):
    # The order of root must be p-1. Hence the unit group has size p-1.
    require(prod(factors) == p-1 and all(map(prime, set(factors))), p)
    require(pow(root, p-1, p) == 1, p)
    for z in set(factors):
        require(pow(root, (p-1)//z, p) != 1, (p, z))


def examples():
    data = [
        (-17926163949, 71056290991, 9776645624868908249561,
         [2, 2, 2, 5, 983, 4729, 12619, 34273, 121571], [(15, 15), (3, 3)]),
        (8260827171, 5932251269, 2141944687972357481,
         [2, 2, 2, 5, 313, 2129, 41333, 1944157], [(1, 13), (3, 4)]),
    ]
    mod = 7*(17*19)**2
    for A, B, p, factors, phases in data:
        is_certificate(p, factors)
        # xi = (3+theta) * (A+B theta)^2 / D
        D = A*A-2*B*B
        X, Y = 3*(A*A+2*B*B)+4*A*B, A*A+2*B*B+6*A*B
        require(D == -p and gcd(gcd(X,Y),D) == 1 and X*X-2*Y*Y == 7*D*D, p)
        require(gcd(D,mod) == 1 and (X-3*D) % mod == (Y-D) % mod == 0, p)
        for n, zs, exps in zip([17, 19], [(137,8297), (37,179057)], phases):
            Q = pell(n)[1]
            require(prod(zs) == Q and gcd(Q,D) == 1, n)
            x = ratio(X, Y, Q)
            # Also evaluate the rational expression for w*(v/vbar)^2.
            require(x == mul(ratio(3, 1, Q), power(ratio(A, B, Q), 2, Q), Q), n)
            require(power(x, n, Q) == power(x, (Q-epsilon(n))//2, Q) == ONE, n)
            units = {power((3, 2), b, Q) for b in range(2*n)}
            require((x in units) == (exps[0] == exps[1]), n)
            C = 0
            for z, a in zip(zs, exps):
                require(local(n,z) is not None and ratio(X, Y, z) == power(DELTA,a,z), (n,z))
                C += epsilon(z)*((z-epsilon(z))//n)*a
            require(C % n == predict(n)[0], n)
        print(f"Prime denominator {p}, two half powers pass, exponents {phases}.")


def orders():
    expected = {17: (4148, 61, 17), 19: (89528, 4712, 361),
                29: (891209643, 1, 1), 31: (34362384, 3299, 31),
                41: (436715005017102, 1, 1), 43: (118399262140768, 2753471212576, 43)}
    costs = {}
    for n, (o,d,g) in expected.items():
        Q = pell(n)[1]
        w = ratio(3, 1, Q)
        r, s = prod(FACTORS[n]), PERIODS[n]
        units = {power((3,2), i, Q) for i in range(2*n)}
        require(len(units) == 2*n, n)
        def minimal(x, t, group):
            remaining = t
            require(power(x, t, Q) in group, (n, t))
            for z in {2, n, *FACTORS[n]}:
                if t % z == 0:
                    require(prime(z) and power(x, t//z, Q) not in group, (n, t, z))
                    remaining = strip(remaining, z)
            require(remaining == 1, (n, t, remaining))
        minimal(w, o, {ONE})
        minimal(w, r, units)
        signs = {ONE, (Q-1,0)}
        minimal(power(w,n,Q), s, signs)
        ne = (Q-epsilon(n))//2
        require(o//gcd(o, ne) == d and r in (s, n*s), n)
        require((n**(valuation(n,s)+1) if r == n*s else 1) == g, n)
        costs[n] = lcm(d,g)
        # Including the first admissible exponent when it is odd.
        for c in [1,3,5,n,n*n,2*n+1,2*d+1,102269,costs[n]]:
            x = power(w,c,Q)
            rc, sc = r//gcd(r,c), s//gcd(s,c)
            minimal(x,rc,units)
            minimal(power(x,n,Q),sc,signs)
            require((rc == sc and power(x,ne,Q) == ONE) == (c % costs[n] == 0), (n,c))
            if n in (29,31) and c == 102269:
                require(rc == sc == {29:30731367,31:336}[n], n)
    for k in [9, 15, 21]:
        length = lcm(costs[2*k-1], costs[2*k+1])
        require((length % 2 == 1) == (k == 15), k)
        if k == 15:
            require(prime(pell(29)[1]) and length == 102269 and power(ratio(3,1,pell(29)[1]),length,
                                             pell(29)[1]) != ONE, k)
        print(f"k={k}, required odd exponent must be a multiple of {length}.")


def quotients(ks):
    ns = sorted(n for k in ks for n in [2*k-1,2*k+1])
    require(len(ns) == 14738 and [n for n in ns if predict(n)[2] == 0] == [31], "indices")
    for n in ns:
        C, _, e = predict(n)
        y = quotient(n,3,2)[1]
        v = quotient(n,2,-3)[1]
        require(v and (y-C) % n == 3*v % n, n)
        z = n*n
        w = ratio(3,1,z)
        require(power((3,2),z-1,z) == (1, (4*epsilon(n)*e % n)*n), ("beta",n))
        require(power(w,z-1,z) == (1,(2*y % n)*n), ("w",n))
        # The difference between the two quotients for xi = gamma beta^m w^a.
        m, a = 5, 2
        u = mul(power((3,2),m,z),power(w,a,z),z)
        delta_C = 2*a*C+4*epsilon(n)*e*m
        require(power(u,z-1,z) == (1, ((delta_C+6*a*v) % n)*n), n)
    require(prime(38629) and quotient(38629,2,-3)[1] == 0, "outside the pairs")
    for k, m, expected in [(9,0,(0,0)),(15,1488,(7,0)),(21,172,(25,0))]:
        p, q = 2*k-1, 2*k+1
        a = 2*lcm(prod(FACTORS[p]),prod(FACTORS[q]))
        for n, target in zip((p,q),expected):
            Q = pell(n)[1]
            def unit(z):
                return mul(power(ratio(3,1,z),a,z), power((3,2),m,z), z)
            require(unit(Q) == ONE, n)
            require(power(unit(n*n),n*n-1,n*n) == (1,n*target), n)
            require(target == 6*a*quotient(n,2,-3)[1] % n, n)
        print(f"k={k}, joint relation with a={a}, m={m}, quotients {expected}.")
    print("All 14,738 imaginary coefficients are nonzero. Only n=31 divides e.")


def witnesses(ks):
    rows = [tuple(map(int, row.split())) for row in table("integral-factors")]
    require(len(rows) == len({k for k, n, z, chi in rows}) == 3553, "witness list")
    counts = Counter()
    for k, n, z, chi in rows:
        require(k in ks and n in [2*k-1,2*k+1] and local(n,z) is not None, (k,n,z))
        S = z-epsilon(z)
        ne, rem = divmod((pell_mod(n,2*S)[1]-epsilon(n)) % (2*S), 2)
        require(not rem, n)
        w = ratio(3,1,z)
        require(chi in (-1,1) and pow(7,(z-1)//2,z) == chi % z, z)
        require(power(w,S//2,z) == (chi % z,0), z)
        require(power(w,ne*strip(S,2),z) != ONE, (k,n,z,"even order"))
        if chi == -1:
            require(ne % (S & -S) != 0, (n,z,"norm obstruction"))
        counts[chi] += 1
    require(counts == {-1:2847,1:706}, counts)
    print("3,553 pairs exclude every input with denominator a power of 7.")
    print("The 2,847 negative signs also exclude arbitrary denominators coprime to the moduli.")


def constants():
    # Rational enclosures, avoiding rounded floating point in the logarithm comparisons.
    # For 0 < x < N+2 the tail beginning at degree N+1 is bounded geometrically.
    def exp_bounds(x, N=90):
        x = F(x)
        require(0 < x < N+2, x)
        term = total = F(1)
        for i in range(1,N+1):
            term *= x/i
            total += term
        return total, total + term*x/(N+1)/(1-x/(N+2))

    require(exp_bounds(1)[1] < F("2.719") and exp_bounds(F(".7"))[0] > 2, "e, log 2")
    require(exp_bounds(F(".881"))[1] < F("2.4142") and F("1.4142")**2 < 2, "log alpha")
    require(exp_bounds(F("1.946"))[0] > 7 and exp_bounds(F("1.1"))[0] > 3, "7 and 3")
    require(exp_bounds(35)[0] > 8*10**14 and exp_bounds(10)[1] < F(10**6,3), "B")
    require(exp_bounds(5)[1] < 149, "cofactor")
    require(exp_bounds(2)[0] > 5 and exp_bounds(3)[0] > 12, "height and error terms")
    require(F("1.733")**2 > 3 and
            F("1.5")*F("2.719")*30**6*27*F("1.733") < 140*10**9, "Matveev C1")
    require(140*10**9*4*4*5*F(1,10**15)*F("1.7")*36 == F(".68544"), "constant")
    require((F(".881")*F(3,4)-F("1.946")/3)*97 > F("1.1"), "phase cutoff")
    print("Rational checks of the logarithmic estimates passed.")


def direction():
    # At 19 the sign is positive. The required coordinate would be 8 mod 37.
    # At 619 the third multiple gives a negative sign and a scalar of -953.
    for n, z, a, b, sign, coeff in [(19,37,1,3,1,(-11,8)), (619,1237,3,7,-1,(-953,674))]:
        require(local(n,z) == 1, (n,z))
        C,j,e = predict(n)
        require(C and e and (b*e-a*j) % n == 0, n)
        require(power(ratio(3,1,z),n*a,z) == (sign % z,0), (n,z))
        x,y = 1,0
        for i in range(a):
            x,y = 3*x+2*y, x+3*y
        for i in range(b):
            x,y = -x+2*y, x-y
        require((x,y) == coeff and 0 < abs(y if sign == 1 else x) < z, (n,z))
    # The prime 61 is too shallow for the prescribed character at 31.
    require((pell(31)[1]+1)//62 % 31**2 == 31, "31-adic valuation")
    require(predict(31) == (22,11,0) and local(31,61) == 1 and (61+1) % (31*31), 31)
    print("Two signed coordinate examples and the singular index 31 passed.")


def coverage(ks, binary):
    previous = list(map(int, table("gap-remaining")))
    cases = [k for k in previous if k <= 70000]
    new = table("integral-half")
    ns = [2*k-1 for k in cases]
    require(len(ks) == 7369 and sorted(set(previous) & ks) == previous and
            len(previous) == 1242 and len(cases) == 7, "previous coverage")
    require(ns == [int(l.split()[0]) for l in new] and
            half_rows("integral-half") == set(cases), "indices")
    require(new[0] == "130841 166370 385052628 681628728 failure", "direct squaring")
    if binary:
        require(runs(binary, ["--half"], ns) == new, "GMP half powers")
    left = list(map(int,table("integral-remaining")))
    require(previous[7:] == left and len(left) == 1235 and left[0] == 70341 and
            sum(k < left[0] for k in ks) == 795, "remaining")
    print("Seven new full half powers", "recomputed." if binary else "read from diagnostics.")
    print("6,134 pairs covered. All 795 through k=70,340. Next k=70,341.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--half", type=Path, help="recompute all seven with the pell_lift.c binary")
    args = parser.parse_args()
    ks = all_k()
    orders()
    examples()
    witnesses(ks)
    quotients(ks)
    constants()
    direction()
    coverage(ks, args.half)


if __name__ == "__main__":
    main()
