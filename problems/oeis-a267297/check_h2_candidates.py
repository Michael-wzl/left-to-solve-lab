#!/usr/bin/env python3
"""Count odd twin-index candidates and cross-check three tests for the lower Pell divisor."""
import argparse
from math import isqrt


def prime_table(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            start = p * p
            prime[start::p] = bytes((limit - start) // p + 1)
    return prime


def pell_mod(n, q):
    """Return the two coefficients of (1 + sqrt(2))**n modulo q."""
    a, b = 1, 0
    for bit in bin(n)[2:]:
        a, b = (a*a + 2*b*b) % q, (2*a*b) % q
        if bit == "1":
            a, b = (a + 2*b) % q, (a + b) % q
    return a, b


def sun_form(q):
    """Find an odd pair (a,b) with q = 2a^2 + 27b^2 for q = 5 mod 24."""
    for b in range(1, isqrt(q // 27) + 1, 2):
        a = isqrt((q - 27*b*b) // 2)
        if a % 2 and 2*a*a + 27*b*b == q:
            return a, b
    return None


def analyze(limit):
    prime = prime_table(12 * limit + 1)
    twins = robbins = prime_q = cubic = 0
    first = past_interval = first_miss = None
    for k in range(7, limit + 1, 2):
        p = 2*k - 1
        if not (prime[p] and prime[p + 2]):
            continue
        twins += 1
        if prime[4*k + 1]:
            robbins += 1
            continue
        q = 6*p - 1
        if not prime[q]:
            continue
        prime_q += 1
        form = sun_form(q)
        divides = pell_mod(p, q)[1] == 0
        # If q divides P_p, the converse proof constructs a root with this trace.
        m = (4*p + 1) // 3
        root = (2 * pell_mod(m, q)[0]) % q
        root_works = (root**3 + 3*root - 2) % q == 0
        if (form is not None) != divides or root_works != divides:
            raise AssertionError((k, p, q, form, root))
        if divides:
            cubic += 1
            row = k, p, p + 2, q, root, form
            if first is None:
                first = row
            if k > 140000 and past_interval is None:
                past_interval = row
        elif first_miss is None:
            first_miss = k, p, p + 2, q

    print(f"Odd k from 7 through {limit:,}")
    print(f"Both ordinary indices prime           {twins:>6,}")
    print(f"Removed by Robbins                    {robbins:>6,}")
    print(f"Surviving Robbins                     {twins - robbins:>6,}")
    print(f"Of these, q = 12k-7 prime             {prime_q:>6,}")
    print(f"Further pairs removed by the cubic    {cubic:>6,}")
    print(f"Remaining after both tests            {twins - robbins - cubic:>6,}")
    print("Example format (k, p, p+2, q, cubic root, (a,b))")
    print("First additional exclusion", first)
    print("First additional exclusion past k=140000", past_interval)
    print("First prime q without a root (k, p, p+2, q)", first_miss)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=1_000_000)
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("limit must be nonnegative")
    analyze(args.limit)
