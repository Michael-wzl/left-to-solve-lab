#!/usr/bin/env python3
"""Count the R1.H2 pairs removed by linear prime divisors after Robbins and Sun."""
from collections import Counter
from math import gcd, isqrt

from check_h2_candidates import pell_mod, prime_table, sun_form

LIMIT = 1_000_000
MAX_MULTIPLIER = 1024


def trace(m, t, q):
    """Compute C_m(t) mod q by maintaining consecutive traces (C_j, C_{j+1})."""
    a, b = 2, t % q
    for bit in bin(m)[2:]:
        middle = (a*b - t) % q
        if bit == "0":
            a, b = (a*a - 2) % q, middle
        else:
            a, b = middle, (b*b - 2) % q
    return a


def root_witness(n, m, q):
    # C_m(C_a(-6)) = C_{ma}(-6), and the Pell ratio has order n.
    if gcd(m, n) == 1:
        return trace(pow(m, -1, n), -6, q)
    # Here n is prime and divides m, so q <= MAX_MULTIPLIER**2 + 1.
    return next(t for t in range(q) if trace(m, t, q) == q - 6)


def old_survivors(prime):
    for k in range(9, LIMIT + 1, 6):
        p = 2*k - 1
        if not (prime[p] and prime[p + 2]) or prime[4*k + 1]:
            continue
        q = 6*p - 1
        if prime[q] and sun_form(q) is not None:
            continue
        yield k


def candidates(k):
    """Enumerate every allowed shape beyond the two old tests in increasing m."""
    p, s = 2*k - 1, 2*k + 1
    for m in range(8, MAX_MULTIPLIER + 1, 8):
        yield p, m, m*p + 1
        yield s, m, m*s + 1
        if m + 2 <= MAX_MULTIPLIER:
            yield s, m + 2, (m + 2)*s - 1
        if m + 6 <= MAX_MULTIPLIER:
            yield p, m + 6, (m + 6)*p - 1


def has_factor(n, m, q, prime, divisors):
    # The base-2 Fermat test only rejects composites. For larger moduli,
    # use complete trial division on every possible positive certificate.
    if q < len(prime):
        if not prime[q]:
            return False
    elif q % 3 == 0 or q % 5 == 0 or pow(2, q - 1, q) != 1:
        return False
    if pell_mod(n, q)[1]:
        return False
    if q >= len(prime):
        for d in divisors:
            if d*d > q:
                break
            if q % d == 0:
                return False
    t = root_witness(n, m, q)
    if trace(m, t, q) != q - 6:
        raise AssertionError((n, m, q, t))
    return True


def collect():
    max_q = MAX_MULTIPLIER * (2*LIMIT + 1) + 1
    prime = prime_table(max(12*LIMIT + 1, isqrt(max_q)))
    divisors = [d for d in range(2, isqrt(max_q) + 1) if prime[d]]
    positions = Counter()
    rows = []
    lower = upper = both = total = family_total = 0
    for k in old_survivors(prime):
        total += 1
        family_total += k % 30 == 21
        p, s = 2*k - 1, 2*k + 1
        lo = has_factor(p, 8, 8*p+1, prime, divisors)
        hi = has_factor(s, 16, 16*s+1, prime, divisors)
        lower += lo
        upper += hi
        both += lo and hi
        for n, m, q in candidates(k):
            if has_factor(n, m, q, prime, divisors):
                positions[m] += 1
                rows.append((k, n, q))
                break
    return rows, positions, total, lower, upper, both, family_total


def lean_blocks():
    """Emit only integer data. Lean verifies every arithmetic assertion separately."""
    rows, *_ = collect()
    declarations = []
    names = []
    for start in range(0, len(rows), 48):
        name = f"multiplierBlock{len(names)}"
        names.append(name)
        triples = ", ".join(f"({k},{n},{q})" for k, n, q in rows[start:start+48])
        declarations.append(f"private noncomputable def {name} : List (ℕ × ℕ × ℕ) := [{triples}]")
    declarations.append(f"private noncomputable def blocks := [{', '.join(names)}]")
    return "\n".join(declarations)


def analyze():
    rows, positions, total, lower, upper, both, family_total = collect()
    print(f"Survivors of the old tests through k={LIMIT:,}: {total:,}")
    print(f"Lower endpoint: {lower}, upper endpoint: {upper}, both: {both}")
    print(f"Distinct pairs removed by the two endpoints: {lower+upper-both}")
    print("Multiplier limit     Additional exclusions     Remaining")
    for bound in (8, 16, 32, 64, 128, 256, 512, 1024):
        count = sum(v for m, v in positions.items() if m <= bound)
        print(f"{bound:16,} {count:25,} {total-count:13,}")
    print(f"Additional exclusions above k=140,000: {sum(k > 140000 for k, _, _ in rows):,}")
    family = [(k, n, q) for k, n, q in rows if k % 30 == 21]
    split = [(k, n, q) for k, n, q in family if n == 2*k-1 and q == 8*n+1]
    print(f"k = 21 mod 30: {family_total:,} twin pairs, {len(family):,} excluded, "
          f"including {len(split):,} with 8p+1")
    k, n, q = next(row for row in split if row[0] > 140000)
    print("First such example above k=140,000 (k, p, q, t):", (k, n, q, root_witness(n, 8, q)))


if __name__ == "__main__":
    analyze()
