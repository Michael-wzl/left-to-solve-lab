#!/usr/bin/env python3
"""The factor 3 in the missing part of a Pell period. Python 3.9+, no dependencies."""
import argparse
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
from subprocess import check_output

from check_h2_candidates import prime_table
from check_norm_seven import DELTA, ONE, all_k, epsilon, pell_mod, power, predict, ratio, require
from check_pell_lift import mul, pell
from check_rank_obstruction import local

HERE = Path(__file__).resolve().parent
TAG = 1000000007


def character(x, y):
    return (pow(4, y*pow(x, -1, 3) % 3, 7) *
            pow((x+y)*pow(x-y, -1, 7), 2, 7)) % 7


def check_symbols(z, x, y):
    """Check both signed characters, including the actual sqrt(2) coefficient."""
    sig = epsilon(z)
    c = 1 if sig == 1 else 2
    require(x*x+6*y*y == c*z and (z-sig) % 3 == 0, (z, x, y))
    root = (-pow(2, -1, z) % z, 3*y*pow(2*x, -1, z) % z)
    a = y*pow(x, -1, 3) % 3
    b = {1: 0, 4: 1, 2: 2}[character(x, y)]
    for v, j in [(DELTA, a), (ratio(3, 1, z), b)]:
        require(power(v, (z-sig)//3, z) == power(root, sig*j % 3, z),
                (z, x, y, v, j))
    return b


def prime_controls():
    limit = 1000000
    prime = prime_table(limit)
    expected = {z for z in range(9, limit+1, 4) if prime[z] and (z-epsilon(z)) % 3 == 0}
    seen = set()
    for c in (1, 2):
        for y in range(1, isqrt(c*limit//6)+1):
            for x in range(1, isqrt(c*limit-6*y*y)+1):
                z, r = divmod(x*x+6*y*y, c)
                if r or z <= 7 or z % 4 != 1 or not prime[z]:
                    continue
                require(z not in seen, z)
                seen.add(z)
                check_symbols(z, x, y)
    require(seen == expected and len(seen) == 19522, len(seen))
    print("Both signed cubic formulas at all", len(seen), "eligible primes through", limit)


def form(b, root):
    """Reduce the lattice X = root*Y mod b using the metric X^2+6Y^2."""
    require(b > 1 and (root*root+6) % b == 0, (b, root))
    x, y, u, v = b, 0, root % b, 1
    while True:
        if x*x+6*y*y < u*u+6*v*v:
            x, y, u, v = u, v, x, y
        size = u*u+6*v*v
        m = (2*(u*x+6*v*y)+size)//(2*size)
        if m == 0:
            require(size == (1 if epsilon(b) == 1 else 2)*b and
                    (u-root*v) % b == 0 and gcd(v, b) == 1 and gcd(u, v) == 1, (b, u, v))
            return (u, v) if u > 0 else (-u, -v)
        x, y = x-m*u, y-m*v


def prime_form(z):
    # A nontrivial cubic root gives a square root of -6, independent of the input w.
    for a in range(4, z):
        if (a*a-2) % z:
            u, v = power(ratio(a, 1, z), (z-epsilon(z))//3, z)
            if (u, v) != ONE:
                return form(z, -4*v)
    raise ValueError(z)


def h(n):
    return predict(n)[1]*pow(3, -1, n) % n


def oriented(n, b, f, d, exponent):
    """Orient the representation by F or F^n, on the primitive portion b."""
    v = power(f, exponent, b)
    x, y = form(b, -4*v[1])
    slope = exponent*((epsilon(b)*b-1)//3)*pow(d, -1, 3) % 3
    require(y % 3 == 0 and character(x, y) == pow(4, slope, 7), (n, b, x, y))
    require(v == (-pow(2, -1, b) % b, 3*y*pow(2*x, -1, b) % b), (n, b, v))
    return x, y


def local_cases(ks):
    counts = Counter()
    groups = set()
    failed, mismatched = set(), set()
    for line in (HERE/'gap-pairs.txt').read_text().splitlines():
        k, n, *primes = map(int, line.split())
        require(k in ks and abs(n-2*k) == 1, (k, n))
        for z in primes:
            s = z-epsilon(z)
            if s % 3:
                continue
            require((n, z) not in groups and z % 4 == 1 and s % (2*n) == 0 and
                    pell_mod(n, z)[1] == 0, (n, z))
            groups.add((n, z))
            # Prime divisors of z must also divide P_n, hence are 2*j*n +/- 1.
            for j in range(1, (isqrt(z)+1)//(2*n)+1):
                require(z % (2*j*n-1) and z % (2*j*n+1), (n, z, j))
            x, y = prime_form(z)
            noncube = bool(check_symbols(z, x, y))
            require(y % 3 == 0 and noncube == bool(x*y % 7), (n, z, x, y))
            # d/n = e/3 modulo s. Evaluate at z independently of the form.
            mod = 6*n*s
            a, rem = divmod((pell_mod(n, mod)[1]-epsilon(n)) % mod, 6*n)
            require(rem == 0 and a % 3, (n, z))
            w = ratio(3, 1, z)
            f = power(w, n*a, z)
            examples = {18727613: (1, 0), 111581: (55790, 55200)}
            if z in examples:
                require(f == examples[z], (z, f))
            v = mul(power(w, a, z), power(DELTA, n-h(n), z), z)
            require(power(v, n, z) == f, (n, z, "projection"))
            passed = power(f, 3, z) == ONE
            deep = s % 9 == 0
            if deep and noncube:
                require(not passed, (n, z, "too much 3"))
                failed.add((k, n))
            if passed:
                require(not noncube if deep else noncube == (f != ONE), (n, z))
                require(power(v, 3, z) != ONE, (n, z, "passing prediction"))
                mismatched.add((k, n))
                if f != ONE:
                    oriented(n, z, f, n*a, 1)
                    oriented(n, z, f, n*a, n)
            counts[deep, noncube, passed, f == ONE, power(v, 3, z) == ONE] += 1
    print("Eligible Pell factors", len(groups), "by 9|S, noncube, H, F=1, U^3=1")
    for flags, total in sorted(counts.items()):
        print("".join(str(int(f)) for f in flags), total)
    require(sum(t for (deep, nc, *_), t in counts.items() if deep and nc) == 469, counts)
    require(sum(t for (deep, _, ok, ident, _), t in counts.items() if deep and ok and ident)
            == 15, counts)
    require(sum(t for (deep, _, ok, ident, _), t in counts.items() if deep and ok and not ident)
            == 26, counts)
    require(len(groups) == 2151 and sum(t for (_, _, ok, _, _), t in counts.items() if ok)
            == 327, counts)
    for cases, sizes in [(failed, (447, 442)), (mismatched, (316, 313))]:
        require((len(cases), len({k for k, _ in cases})) == sizes, sizes)
    for z, expected in [(78049, (125, 102)), (18727613, (5126, 1365)), (111581, (94, 189))]:
        x, y = prime_form(z)
        require((x, abs(y)) == expected, z)


def signed_periods():
    for n, sign, missing, target in [(29, 1, 25, (150698, 105207)),
                                     (41, -1, 2, (10203035, 16546692))]:
        q = pell(n)[1]
        w = ratio(3, 1, q)
        s = local(n, q)  # trial division and exact order at these two prime Q
        e = (q-epsilon(n))//(2*n)
        a, rem = divmod(e, s)
        require(rem == 0 and a == missing*(1 if sign == 1 else 2) and
                power(w, n*s, q) == (sign % q, 0) and s % 3 == 0, n)
        i = predict(n)[1]*pow(3*a, -1, n) % n
        u, v = mul(power(w, s//3, q), power(DELTA, n-i, q), q)
        g = (sign*u % q, sign*v % q)
        require(power(g, n*a, q) == power(w, n*e//3, q) and power(g, 3, q) == ONE, n)
        x, y = form(q, -4*g[1])
        residue = 9 if epsilon(n)*n*a % 3 == 1 else -9
        require((x, y) == target and (y-residue*x) % 21 == 0, (n, x, y))
        print("n, signed period, sign, M, form, slope", n, s, sign, missing, x, y, residue)

def run(binary, ns, tweak=0):
    data = "".join(f"{n} {(h(n)+tweak) % n}\n" for n in ns)
    rows = check_output([Path(binary).resolve()], input=data, text=True).splitlines()
    require(len(rows) == len(ns), (len(rows), len(ns)))
    return rows


def small_controls(ks, binary):
    ns = [n for k in sorted(ks) if k <= 1000 for n in (2*k-1, 2*k+1)]
    require(len(ns) == 60, len(ns))
    rows = run(binary, ns)
    passes = []
    for n, row in zip(ns, rows):
        q = pell(n)[1]
        e, rem = divmod(q-epsilon(n), 2*n)
        require(not rem and e % 3 == 0 and e % 9, n)
        w = ratio(3, 1, q)
        x, y = power(w, e//3, q)
        u, v = mul((x, y), power(DELTA, n-h(n), q), q)
        a, b = power(w, n*e//3, q)
        parts = [gcd(q, u-1, v), gcd(q, 2*u+1), gcd(q, a-1, b), gcd(q, 2*a+1)]
        i, j, A, B = parts
        expected = [n, h(n), q.bit_length(), *[c % TAG for c in (x, y, a, b)],
                    *['Q' if c == q else c for c in parts]]
        require(row == " ".join(map(str, expected)), (row, expected))
        for value, div in [(power(w, n*e, q), A*B), (power((u, v), 3, q), i*j)]:
            require(gcd(q, value[0]-1, value[1]) == div, n)
        if B > 1:
            oriented(n, B, (a, b), n*e//3, 1)
            X, Y = oriented(n, B, (a, b), n*e//3, n)
            if B == q:
                sign = epsilon(n)*(1 if n % 3 == 1 else -1)
                require((Y-9*sign*X) % 21 == 0, (n, X, Y))
        if A*B == q:
            require(i*j == q and (A == q or B == q), (n, row))
            passes.append((n, A == q))
        if n == 1301:
            root = power(ratio(5, 1, q), (q+1)//3, q)
            X, Y = form(q, -4*root[1])
            require((X % TAG, Y % TAG) == (91028057, 609428241)
                    and Y % 21 == 0 and X*X+2646*(Y//21)**2 == 2*q, n)
        if n in (17, 19, 29, 31, 41, 101, 523, 1301):
            print(row)
    require(passes == [(29, False), (41, False), (101, False), (523, False), (1301, True)],
            passes)
    # Wrong predicted exponents leave F invariant but destroy both predictions.
    for row, correct in zip(run(binary, [29, 1301], 1), ["1 Q", "Q 1"]):
        require(row.endswith(" 1 1 " + correct), row)
    print("Full-modulus GMP controls", len(rows), "plus two wrong exponents")


def large(ks, binary):
    remaining = list(map(int, (HERE/'long-remaining.txt').read_text().splitlines()))
    require(remaining == sorted(set(remaining)) and set(remaining) <= ks, "prior list")
    cases = remaining[8:17]
    ns = [2*k-1 for k in cases]
    rows = (HERE/'missing-thirds.txt').read_text().splitlines()
    require(len(rows) == len(cases) == 9, "number of rows")
    for n, row in zip(ns, rows):
        nn, exponent, bits, *tags, i, j, a, b = map(int, row.split())
        require((nn, exponent) == (n, h(n)) and len(tags) == 4 and
                all(0 <= t < TAG for t in tags) and (i, j, a, b) == (1, 1, 1, 1), row)
        require(bits == pell_mod(n, 1 << (2*n))[1].bit_length(), n)
    if binary:
        require(run(binary, ns) == rows, "GMP recomputation")
    suffix = remaining[17:]
    require(len(ks) == 7369 and len(remaining[8:]) == 1184 and len(suffix) == 1175
            and suffix[0] == 86871 and sum(k < suffix[0] for k in ks) == 942
            and Counter(k % 12 for k in suffix) == {3: 585, 9: 590}, "coverage")
    print("Large rows", "recomputed" if binary else "read from file", cases)
    print("Reusing earlier exclusions,", len(ks)-len(suffix), "of", len(ks),
          "with", len(suffix), "remaining from", suffix[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", required=True, help="compiled check_missing_factor executable")
    parser.add_argument("--recompute", action="store_true", help="also recompute all nine large powers")
    args = parser.parse_args()
    ks = all_k()
    prime_controls()
    local_cases(ks)
    signed_periods()
    small_controls(ks, args.controls)
    large(ks, args.controls if args.recompute else None)


if __name__ == "__main__":
    main()
