#!/usr/bin/env python3
"""Upper bounds for the product contributed by short local orders.

Uses outward integer rounding. It never assumes the orders have been found.
"""
from collections import Counter
from math import isqrt
from functools import lru_cache

from check_integral_candidates import D, K, L, R, constants, divisors, sieve
from check_norm_seven import all_k, predict, require
from check_period_gap import table


def root3(x):
    a = 1 << ((x.bit_length()+2)//3)
    while True:
        b = (2*a + x//(a*a))//3
        if b >= a:
            return a
        a = b


def ceiling(a, b):
    return (a+b-1)//b


# Lengths are in thousandths of log(1+sqrt(2)).
UNIT = 1000


def estimate(n, ds, limits):
    _, j, e = predict(n)
    require(e != 0, n)
    b = j*pow(e,-1,n) % n
    residue = D*b-K
    modulus = D*n

    @lru_cache(maxsize=None)
    def best(d):
        # The area bound from the return lattice also works for all
        # orders dividing d. The extra 1 rounds the root upwards.
        cost = isqrt(ceiling(L*n*d*UNIT**2,R))+1
        chosen = d
        for a in range(d,1+(cost*2*R)//(L*UNIT),d):
            main = ceiling(a*L*UNIT,2*R)
            if main >= cost:
                break
            t = (residue*a)%modulus
            penalty = ceiling((min(t,modulus-t)+a)*UNIT,D)
            if main+penalty < cost:
                cost, chosen = main+penalty, a
        return cost, chosen

    def cover(y):
        # Greedy covering by multiples, largest uncovered divisor first.
        remaining = [d for d in ds if d <= y]
        total = 0
        while remaining:
            d = remaining.pop()
            c, a = best(d)
            total += c
            if total >= (n-2)*UNIT:
                return None
            remaining = [v for v in remaining if a % v]
        return total

    values = [cover(y) for y in limits]
    best.cache_clear()
    return values


def limits(n):
    return [root3(n), 2*root3(n), 4*root3(n), isqrt(n), 2*isqrt(n),
            5*isqrt(n), root3(n*n), n//10, 2*n//3, n, 2*n]


def main():
    constants()
    cases = list(map(int,table("integral-remaining")))
    ks = all_k()
    require(len(cases) == len(set(cases)&ks) == 1235, "input cases")
    ns = [n for k in cases for n in (2*k-1,2*k+1)]
    data = sieve(set(ns),2*max(ns))
    rows = {}
    for n in ns:
        ds = sorted(divisors(2*n, data[n]))
        rows[n] = estimate(n,ds,limits(n))
    expected = [
        (2470,1235,1235,2470), (2470,1235,1235,2470), (2470,1235,1235,2429),
        (2377,1235,1142,1968), (2006,1235,771,1531), (1516,1168,348,996),
        (1131,977,154,660), (338,320,18,190), (126,116,10,87),
        (98,91,7,78), (79,75,4,68),
    ]
    print("Cutoff number, sides, pairs with at least one side, both sides, sides below sqrt(Q)")
    for i in range(len(limits(ns[0]))):
        counts = Counter(sum(rows[n][i] is not None for n in [2*k-1,2*k+1]) for k in cases)
        half = sum(rows[n][i] is not None and 2*rows[n][i] < (n-2)*UNIT for n in ns)
        result = counts[1]+2*counts[2], counts[1]+counts[2], counts[2], half
        require(result == expected[i], (i,result))
        print(i,*result)
    require(rows[140683][-1] == 1313532, "example at 70341")


if __name__ == "__main__":
    main()
