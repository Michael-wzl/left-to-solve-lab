#!/usr/bin/env python3
"""Check the full periods at k=51 and 261 and count actual local periods."""
import argparse
from collections import Counter
from math import gcd, lcm, prod
from pathlib import Path
import subprocess

from check_pell_lift import ONE, exponent, passes, pell, pell_mod, power, prime, ratio, require
from check_rank_obstruction import all_k, factors, indices, local, rank

# For each p, a witness and the prime factors of p-1 with multiplicity.
# The chain ends in numbers small enough to check by ordinary trial division.
P = 33208411217447051904597066149
CERT = {
    P: (2, [2, 2, 17, 2819, 173238378322762827372019]),
    173238378322762827372019: (2, [2, 3, 7, 23, 179335795365178910323]),
    179335795365178910323: (2, [2, 3, 137, 218170067354232251]),
    218170067354232251: (2, [2, 5, 5, 5, 104119, 8381565991]),
    8381565991: (3, [2, 3, 3, 3, 5, 7, 4434691]),
}


def certify(p):
    if p not in CERT:
        require(p < 5_000_000 and prime(p), p)
        return
    a, fs = CERT[p]
    require(prod(fs) == p-1 and pow(a, p-1, p) == 1, p)
    for f in set(fs):
        certify(f)
        require(gcd(pow(a, (p-1)//f, p)-1, p) == 1, (p, f))


def actual_example():
    certify(P)
    require(indices(51) == (101, 103) and prime(101) and prime(103), 51)
    # Multiples of the first returns suffice. No factorization of P_n is needed.
    ri = 160131898218008486219120778845626071
    rs = 762678485594656409038035674931047325
    require(gcd(ri, rs) == 3 and rs % P == 0, (ri, rs))
    for n, r, j in [(101, ri, 94), (103, rs, 0)]:
        q = pell(n)[1]
        w = ratio(3, 1, q)
        group = {power((3, 2), b, q) for b in range(2*n)}
        require(len(group) == 2*n and power((3, 2), 2*n, q) == ONE, n)
        require(power(w, r, q) == power((3, 2), j, q), n)
        require(r % 3 == 0 and power(w, r//3, q) not in group, n)
    q = pell(103)[1]
    w = ratio(3, 1, q)
    require(power(w, 206*(rs//P), q) != ONE, P)
    bound = 4*pell(17)[0]**2+3
    require(bound == 10336495061767 and bound**3 < 8*q < P**3, bound)
    require(power(w, q-1, q) != ONE, "actual lift")
    print(f"k=51, full gcd 3, prime {P} divides the split period, bound {bound}.")


def return_example():
    require(indices(261) == (523, 521) and prime(521) and prime(523), 261)
    qi, qs = pell(523)[1], pell(521)[1]
    a, ra = divmod(qi+1, 2*523)
    e, re = divmod(qs-1, 2*521)
    b = int(
        "88638710101591795625789162537931514792596846886019051908630737176"
        "25224740403260239682797799583570238016436739160263921115373686191"
        "7434069957134788522699552590487078722483587402343700251975828"
    )
    require(ra == re == 0 and gcd(a, b) == 3, (a, b))
    require(a % 2 == 1 and a % 9 and b % 9 and b % 8 == 4, 261)
    for n, q, r, j in [(523, qi, a, 860), (521, qs, b, 0)]:
        w = ratio(3, 1, q)
        require(power((3, 2), 2*n, q) == ONE, n)
        require(power(w, r, q) == power((3, 2), j, q), (n, r))
        require(power(w, 2*n*(r//3), q) != ONE, (n, "at one third"))
    require(gcd(b, e) == 84 and 4*84 < 521, e)
    require(power(ratio(3, 1, qs), e, qs) not in
            {power((3, 2), j, qs) for j in range(2*521)}, 521)
    print("k=261, full gcd 3, inert lift passes, split gcd 84 contradicts 4r > 521.")


def other_inputs():
    qi, qs = pell(29)[1], pell(31)[1]
    primes = [61, 1301, 3272609]
    require(prime(qi) and prod(primes) == qs and all(map(prime, primes)), 15)
    ei, es = exponent(qi)//58, exponent(qs)//62
    require(ei == 768284175 and ei % 9 == 3 and ei % 7 != 0, ei)
    require(es == 4188992304, es)
    sizes = [exponent(p) for p in primes]
    require(sizes == [62, 1302, 3272608], sizes)
    short = prod(gcd(es, m) for m in sizes[1:])
    strong = prod(gcd(21, m) for m in sizes[1:])
    require(short*6598 == strong*202901696 == prod(sizes[1:]), sizes)
    require(strong == 21 and local(31, primes[-1]) == 8*3299 and es % 3299 != 0, 31)
    for a, b, p, ri, g in [(42255, 19297, 1040736607, 256094725, 1),
                           (440267, 16261, 193306191047, 153656835, 3)]:
        require(prime(p) and a*a-2*b*b == p and p % 8 == 7, p)
        require(gcd(ri, 21) == g, (ri, 21))
        for n, q, r in [(29, qi, ri), (31, qs, 21)]:
            w = ratio(a, b, q)
            group = {power((3, 2), j, q) for j in range(2*n)}
            require(power(w, r, q) in group and passes(w, n, q), (a, b, n))
            for f, _ in factors(r):
                require(power(w, r//f, q) not in group, (p, n, f))
        print(f"k=15, norm {p}, periods {ri} and 21, gcd {g}, both chains pass.")


def split_controls():
    for k in range(9, 3000, 6):
        u = k//3
        n = indices(k)[1]
        j = n-k
        a = pell(u)[0]
        v, b = pell(j//2)
        blocks = [a, 4*a*a+3, 2*b, v]
        require(all(gcd(x, prod(blocks[:i])) == 1 for i, x in enumerate(blocks)), k)
        q = pell(n)[1]
        require(2*prod(blocks) == q-1 and max(blocks) == blocks[1], k)
        require(max(blocks)**3 < 8*q, k)
    print("Checked the split factorization on every odd multiple of 3 from 9 through 2999.")


def period_rank(r):
    return lcm(*(2**a if p == 2 else rank(p, a) for p, a in factors(r)))


def read_factors(rows, ks):
    seen = set()
    for row in rows:
        k, n, z = map(int, row.split())
        require(k in ks and n in indices(k) and (n, z) not in seen, row)
        seen.add((n, z))
        r = local(n, z)
        if r is None:
            continue
        m, rem = divmod(exponent(z), 2*n)
        require(rem == 0 and m % r == 0 and 1 <= m <= 2**22, row)
        h = m//r
        target_sign = -1 if n == indices(k)[0] else 1
        # The sign belongs to n. The sign in m belongs to z and can differ.
        t = (pell_mod(n, 2*n*r)[1] - target_sign) % (2*n*r)
        require(t % (2*n) == 0, row)
        e = t//(2*n)
        passes = (e == 0)
        w = ratio(3, 1, z)
        require(power((1, 1), 2*n, z) == (z-1, 0), row)
        require(power(w, exponent(z)//h, z) == ONE, row)
        require((power(w, 2*n*e, z) == ONE) == passes, row)
        d = period_rank(r)
        require(pell_mod(d, r)[1] == 0, (row, r, d))
        if passes:
            require(2*k*(k-1)*(k+1) % d == 0, (row, r, d))
            require(pell_mod(2*k*(n-k), r)[1] == 0, (row, r, d))
        yield m, r, h, passes


def table(rows, ks):
    counts = Counter()
    for m, r, h, passed in read_factors(rows, ks):
        for threshold in [1, 4096]:
            if m >= threshold:
                counts[threshold, "total"] += 1
                counts[threshold, "passes"] += passed
                if h <= 8:
                    counts[threshold, "h<=8"] += 1
                    counts[threshold, "h<=8 passing"] += passed
        counts["trivial"] += r == 1
    require(counts["trivial"] == 1496, counts)
    for t, expected in [(1, (10761, 2613, 9878, 2396)), (4096, (3972, 23, 3554, 11))]:
        result = tuple(counts[t, key] for key in ["total", "passes", "h<=8", "h<=8 passing"])
        print(f"m >= {t}: total, passing, h<=8, h<=8 passing", result)
        require(result == expected, counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--scan", type=Path, help="compiled scan_factors.c")
    options.add_argument("--rows", nargs="+", type=Path, help="saved --all output in disjoint ranges")
    args = parser.parse_args()
    actual_example()
    return_example()
    other_inputs()
    split_controls()
    if args.scan or args.rows:
        ks = all_k()
        require(len(ks) == 7369, len(ks))
        if args.scan:
            rows = subprocess.check_output([args.scan.resolve(), "0", str(1 << 23), "--all"],
                input="".join(f"{k}\n" for k in sorted(ks)), text=True).splitlines()
        else:
            rows = [s for f in args.rows for s in f.read_text().splitlines()]
        table(rows, ks)


if __name__ == "__main__":
    main()
