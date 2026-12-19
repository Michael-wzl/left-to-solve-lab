#!/usr/bin/env python3
"""Small controls for the power conditions, independent of the Lean proofs."""
import argparse
from collections import Counter
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(condition, context):
    if not condition:
        raise ValueError(context)


def pell(n):
    a, h = 1, 0
    for _ in range(n):
        a, h = a+2*h, a+h
    return a, h


def prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and all(n % i for i in range(3, isqrt(n)+1, 2)))


def pell_pair_mod(n, modulus):
    """Return P_n and P_(n+1) modulo the supplied integer."""
    if n == 0:
        return 0, 1
    x, y = pell_pair_mod(n//2, modulus)
    even = 2*x*(y-x) % modulus
    odd = (x*x+y*y) % modulus
    return (odd, (2*odd+even) % modulus) if n % 2 else (even, odd)


def progression_checks():
    # Use only the base progression. There are no extra CRT restrictions here.
    for r, expected in [(11, (2107, 183, 11)), (71, (1758, 26, 1)), (131, (1701, 11, 3))]:
        require(prime(r) and r % 60 == 11, r)
        total = hits = twins = 0
        for k in range(81, 1000001, 120):
            p = 2*k-1
            z = 2*r*p-1
            if not prime(z):
                continue
            total += 1
            if pell_pair_mod(p, z)[0]:
                continue
            hits += 1
            twins += int(prime(p) and prime(p+2))
            # Compute E modulo z-1, keeping the factor 4 before division.
            h, nxt = pell_pair_mod(k, 4*(z-1))
            numerator = (nxt-h)*(h*h-1)
            require(numerator % 16 == 0 and z % 8 == 5, (r, k, "parity"))
            e = numerator//4 % (z-1)
            require(all(pow(b, e, z) != z-1 for b in (5, 7, 31**2)), (r, k, "sign"))
        require((total, hits, twins) == expected, (r, total, hits, twins))
        print(f"r={r}, {total} primes z, {hits} forced failures, {twins} with twin indices")


def controls():
    # Published Pell-prime indices. The checks below test the formulas on
    # individual sides. They do not certify the primality of the controls.
    indices = [5, 11, 13, 29, 41, 53, 59, 89, 97, 101, 167, 181, 191,
               523, 929, 1217, 1301, 1361]
    tests = synchronized = 0
    for n in indices:
        k = (n+1)//2 if n % 4 == 1 else (n-1)//2
        a, h = pell(k)
        u, v = pell(2*k-1)[1], pell(2*k+1)[1]
        q, other = (u, v) if n == 2*k-1 else (v, u)
        d = q//4
        require(q % 4 == 1 and a*a+1 == 2*h*h, n)
        require(pow(other, (q-1)//(8 if q % 8 == 1 else 4), q) == 1, ("eighth", n))
        for x, modulus in [(h, 8), (a, 16)]:
            divisors = {x, *(r for r in range(3, 1000, 2) if x % r == 0 and prime(r))}
            for r in divisors:
                signed = r if r % 4 == 1 else -r
                expect = (-1)**(((r*r-1)//modulus) % 2)
                require(pow(signed, d, q) == expect % q, (n, modulus, r))
                tests += 1
        for ell in range(1, k+1, 2):
            if k % ell:
                continue
            c, b = pell(ell)
            sign = -1 if ell % 8 in (3, 5) else 1
            for base in (b, c if c % 4 == 1 else -c):
                require(pow(base, d, q) == sign % q, (n, ell, "divisor index"))
            require(pow((c*b)**2, (q-1)//(8 if q % 8 == 1 else 4), q) == 1,
                    (n, ell, "square triangular"))
        if k % 6 != 3:
            continue
        e = a*(h*h-1)//4
        root = (-1)**((k//2) % 2) * pell(4*k)[1]//2
        bases = [5, 7]
        if k % 30 in (9, 21):
            bases.append(31**2)
        for base in bases:
            # The single-side law uses -7. Only E is guaranteed even.
            signed = -7 if base == 7 else base
            require(pow(signed, d, q) == q-1, (k, n, base, "side sign"))
            require(pow(base, e, q) == root % q, (k, n, base))
            synchronized += 1
    print(f"{len(indices)} single-side controls, {tests} divisor signs, "
          f"{synchronized} joint-test reductions verified")


def examples():
    a, h = pell(9)
    u, v = pell(17)[1], pell(19)[1]
    modulus, exponent = u*v, a*(h*h-1)//4
    root = (pell(36)[1]//2) % modulus
    require((modulus, exponent, root) == (7530688524101, 337880508, 3119313320689),
            "k=9 parameters")
    require(root % u == u-1 and root % v == 1, "k=9 signs")
    require(pow(31, 2*exponent, modulus) == 4343035794675 != root, "k=9 mismatch")
    require(pow(7, 7, 29) == 1 and pow(-7, 7, 29) == 28, "signed base at P_5")
    print("k=9 mismatch and signed-base control verified")

    k, p, q = 441, 881, 19381
    require(k % 120 == 81 and p == 2*k-1 and q == 22*p-1, "progression")
    require(all(prime(n) for n in (p, p+2, q)), "prime example")
    for m in range(1, 22):
        for n in (p, p+2):
            for sign, residue in [(1, 1), (-1, 5)]:
                candidate = m*n + sign
                if candidate % 8 == residue:
                    require(not prime(candidate), (m, n, sign))
    u = pell(p)[1]
    require(u % q == 0 and u > q and u % 16 == 1 and q % 8 == 5, "divisibility")
    require(pow(31, u//2, q) != q-1 and pow(5, u//4, q) != q-1, "obstruction")
    print("k=441 verified, first prime of the allowed shapes occurs at m=22")


def remaining():
    ks = [int(k) for k in (HERE/"remaining-k.txt").read_text().splitlines()]
    require(ks[:5] == [10449, 10491, 10659, 10689, 11481], "prefix")
    rest = ks[4:]
    require(len(rest) == len(set(rest)) == 1634 and min(rest) == 11481, "suffix")
    counts = Counter(k % 30 for k in rest)
    require(counts == {9: 485, 15: 468, 21: 681}, "class counts")
    return rest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print only the current suffix")
    rest = remaining()
    if parser.parse_args().list:
        print(*rest, sep="\n")
    else:
        controls()
        examples()
        progression_checks()
        eligible = sum(k % 30 in (9, 21) for k in rest)
        print(f"{len(rest)} remaining, {eligible} in the two classes for 31")
