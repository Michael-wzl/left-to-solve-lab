#!/usr/bin/env python3
"""Enumerate possible small divisors of e using Pell ranks. No period data is assumed."""
from collections import Counter
from fractions import Fraction

from check_h2_candidates import prime_table
from check_norm_seven import all_k, epsilon, pell_mod, predict, require
from check_period_gap import table
from check_rank_obstruction import rank

D = 10**12
R = 881373587019   # R/D < log(alpha) < (R+1)/D
L = 1945910149056  # (L-1)/D < log(7) < L/D
K = 580769179645   # |kappa - K/D| < 1/D
T = 12775789787124 # T/D < log(10^6 / sqrt(8)) < (T+1)/D


def constants():
    def bounds(x):
        term = total = Fraction(1)
        for i in range(1, 80):
            term *= x/i
            total += term
        return total, total+term*x/80/(1-x/81)

    def below(t):
        return t > 1 and (t-1)**2 < 2

    require(below(bounds(Fraction(R,D))[1]) and not below(bounds(Fraction(R+1,D))[0]), "rho")
    require(bounds(Fraction(L-1,D))[1] < 7 < bounds(Fraction(L,D))[0], "log(7)")
    # exp(2*rho*kappa) = (11 + 6 sqrt(2))/7.
    lo = 7*bounds(Fraction(2*(R+1)*(K-1),D**2))[1]-11
    hi = 7*bounds(Fraction(2*R*(K+1),D**2))[0]-11
    require(lo > 0 and lo**2 < 72 < hi**2, "kappa")
    require(8*bounds(Fraction(T,D))[1]**2 < 10**12 <
            8*bounds(Fraction(T+1,D))[0]**2, "finite cutoff")
    require(2**(2*163) > D, "Binet correction")
    require(bounds(Fraction(11,10))[0] > 3, "log(3)")


def sieve(ns, bound):
    data = {n:[] for n in ns}
    ps = prime_table(bound)
    limit = max(ns)+1
    for z in range(2, bound+1):
        if not ps[z]:
            continue
        d = 2 if z == 2 else rank(z)
        for m in range(d,limit+1,d):
            for n in [m-1,m+1]:
                if n not in data:
                    continue
                v = 1
                while (pell_mod(n, 2*n*v*z)[1]-epsilon(n)) % (2*n*v*z) == 0:
                    v *= z
                if v > 1 and (not data[n] or data[n][-1][0] != z):
                    data[n].append((z,v))
    return data


def divisors(limit, factors):
    vals = [1]
    for z,v in factors:
        last = vals[:]
        while v > 1:
            last = [q*z for q in last if q*z <= limit]
            if not last:
                break
            vals += last
            v //= z
    return vals


def evaluate(n, factors):
    _, j, e = predict(n)
    require(e != 0, n)
    b = j*pow(e,-1,n) % n
    maximum = (2*n)//3
    candidates = divisors(maximum, factors)
    # P_n = alpha^n (1+alpha^(-2n))/sqrt(8) for odd n.
    cutoff = (n*R+T)//L
    require((cutoff+1)*(L-1) > n*(R+1)+T+2, (n,"old threshold"))
    if n < 2000 or n == 157771:
        Q = pell_mod(n,4**n)[1]
        exponent = (Q-epsilon(n))//(2*n)
        require(sorted(candidates) == [a for a in range(1,maximum+1) if exponent%a == 0], n)
    old, new, extra, left = [], [], [], []
    for a in candidates:
        if a <= cutoff:
            old.append(a)
            continue
        # Distance to an arithmetic progression is 1-Lipschitz.
        distance = abs((a*(D*b-K)+D*n//2) % (D*n)-D*n//2)
        hi = distance+a
        if 2*R*(n*D-hi) > D*(a*L+22*(D//10)):
            new.append(a)
            if 2*a >= n:
                extra.append(a)
        else:
            left.append(a)
    return old, new, extra, left


def counts(vals):
    return (len(vals),
            sum(len(new)+len(left) for old,new,extra,left in vals),
            sum(len(new) for old,new,extra,left in vals),
            sum(len(extra) for old,new,extra,left in vals),
            sum(not left for old,new,extra,left in vals),
            sum(bool(new) and not left for old,new,extra,left in vals))


def main():
    constants()
    ks = all_k()
    cases = set(map(int, table("integral-remaining")))
    ns = sorted(n for k in ks for n in [2*k-1,2*k+1] if n >= 163)
    data = sieve(set(ns), 2*ns[-1]//3)
    study = {n:evaluate(n,data[n]) for n in ns}
    total = counts(study.values())
    subset = counts([study[n] for k in cases for n in [2*k-1,2*k+1]])
    none_left = Counter(sum(not study[n][3] for n in [2*k-1,2*k+1]) for k in cases)
    require(total == (14726,1126856,872112,613129,2924,1958), total)
    require(subset == (2470,204147,157910,111102,489,310), subset)
    require(none_left == {0:772,1:437,2:26}, none_left)
    print("Indices, old survivors, new exclusions, those at least n/2, empty, newly empty")
    print("All", total)
    print("Unresolved", subset)
    print("Number of sides with no remaining candidate per unresolved pair", sorted(none_left.items()))
    n = 157771
    _, j, e = predict(n)
    b = j*pow(e,-1,n) % n
    require(b == 63486 and sorted(study[n][1]) == [85695,97215] and not study[n][3], n)
    for a, h in [(85695,15377), (97215,105512)]:
        require((a*b-h) % n == 0 and 2*(abs(K*a-D*h)+a) < D*n, (a,h))


if __name__ == "__main__":
    main()
