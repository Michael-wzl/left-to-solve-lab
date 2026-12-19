#!/usr/bin/env python3
"""Exact signed periods, small independent controls and optional GMP replays."""
import argparse
from math import gcd, prod
from pathlib import Path

from check_lift_returns import RETURNS
from check_norm_seven import all_k, epsilon, pell, pell_mod, power, prime, ratio, require
from check_paired_seven import HERE, TAG, adjusted, adjusted_exponent, runs
from check_pell_lift import ONE, mul

FACTORS = {**RETURNS, 11: [29], 13: [3, 3, 11, 13]}
PERIODS = {11: 29, 13: 1287, 17: 244, 19: 4712, 29: 30731367, 31: 1108464,
           41: 5325792744111, 43: 2753471212576}


def controls():
    for n, s in PERIODS.items():
        Q = pell(n)[1]
        w = ratio(3, 1, Q)
        e, rem = divmod(Q-epsilon(n), 2*n)
        require(not rem, n)
        # Both signs are global. A zero second coordinate alone is insufficient.
        signs = {ONE, (Q-1, 0)}
        subgroup = {power((3, 2), j, Q) for j in range(2*n)}
        require(len(subgroup) == 2*n and signs <= subgroup, n)
        factors = FACTORS[n]
        r = prod(factors)
        require(r in (s, n*s) and all(map(prime, factors)), (n, r, s))
        # Check minimality by excluding each quotient by a prime factor.
        for base, time, target in [(w, r, subgroup), (power(w, n, Q), s, signs)]:
            require(power(base, time, Q) in target, (n, time))
            for f in set(factors):
                if time % f == 0:
                    require(power(base, time//f, Q) not in target, (n, time, f))
        cutoff = max(a for a in range(n+1) if 7**a <= 10**6*Q)
        require(7**(cutoff+1) > 10**6*Q and s > cutoff, n)
        H = power(w, n*e, Q) == ONE
        require(H == (n in (11, 13, 29, 41)), (n, H))
        if n in (17, 19):
            require((cutoff, e, e % s) == {17: (14, 33432, 4), 19: (15, 174345, 1)}[n], n)
            actual = {f: power(w, n*(s//f), Q) for f in set(factors) if s % f == 0}
            require(actual == {17: {2: (265505, 0), 61: (813644, 342363)},
                               19: {2: (2864911, 0), 19: (4118212, 895215),
                                    31: (1923705, 4918336)}}[n], (n, actual))
            require(power(w, n*s, Q) == ONE, n)
        print(f"n={n}, cutoff={cutoff}, s={s}, r={r}, H={H}")

    # Separate one-coordinate certificates, independent of the full periods.
    certificates = [(17, 8297, 241, 8, 61, 3536), (19, 179057, 70359, 304, 31, 86113)]
    for n, z, root, d, ell, expected in certificates:
        require(pell(n)[1] % z == 0 and root**2 % z == 2 and d % 2 == 0, n)
        u = (11+6*root)*pow(7, -1, z) % z
        v = pow(u, n*d, z)
        require(v == expected and v != 1 and prime(ell) and pow(v, ell, z) == 1, n)
        require(7**ell > 10**6*pell(n)[1], n)

    # Local half-power condition and the sign at the smaller gcd exponent.
    # Both quadratic characters occur among the controls.
    observed = set()
    for n, z in [(17, 137), (29, 44560482149), (17791, 1565609),
                 (47057, 2164621), (47057, 4423357), (47059, 94117)]:
        require(prime(n) and prime(z) and pell_mod(n, z)[1] == 0, (n, z))
        m, rem = divmod(z-epsilon(z), 2*n)
        require(not rem, (n, z))
        # Only e mod 2m is needed.
        e, rem = divmod((pell_mod(n, 4*n*m)[1]-epsilon(n)) % (4*n*m), 2*n)
        require(not rem, n)
        d = gcd(m, e)
        chi = pow(7, (z-1)//2, z)
        w = ratio(3, 1, z)
        require(power(w, n*e, z) == ONE, (n, z, "local H"))
        require(power(w, n*d, z) == (chi, 0), (n, z, d))
        require(chi in (1, z-1), z)
        if n == 17791:
            require((m, e, d, chi) == (44, 32, 4, z-1) and prime(n-2), n)
        sign = 1 if chi == 1 else -1
        observed.add(sign)
        print(f"n={n}, z={z}, local d={d}, sign={sign}")
    require(observed == {-1, 1}, "both local signs")


def valuation(n, t):
    require(n > 1 and t > 0, (n, t))
    count = 0
    while t % n == 0:
        t //= n
        count += 1
    return count


def joint_controls():
    # Start with a multiple of all three periods. Each r_n puts w^r_n
    # into the subgroup of order 2n, so the product below works.
    # The control k=6 is even and lies outside the proposed theorem.
    # It checks the second branch of the opposite-period comparison.
    for p, q in [(11, 13), (17, 19), (29, 31), (41, 43)]:
        D = pell(p)[1]*pell(q)[1]
        w = ratio(3, 1, D)
        N = p*q
        g, _ = adjusted_exponent(p, q)
        require(g == 1, (p, q))
        signs = {ONE, (D-1, 0)}
        target = {power((3, 2), i, D) for i in range(2*N)}
        require(len(target) == 2*N and signs <= target, (p, q))
        factors = [2, p, q] + FACTORS[p] + FACTORS[q]
        length = prod(factors)

        def first(x, group):
            a = length
            require(power(x, a, D) == ONE, (p, q, a))
            for f in factors:
                if a % f == 0 and power(x, a//f, D) in group:
                    a //= f
            return a

        s = first(power(w, N, D), signs)
        r = first(w, target)
        b = gcd(N, first(adjusted(p, q, D), {ONE}))
        require(r == b*s and b == {11: 11, 17: 323, 29: 31, 41: 43}[p], (p, q, r, s, b))
        for n, other in [(p, q), (q, p)]:
            own = prod(FACTORS[n]) == n*PERIODS[n]
            opposite = valuation(n, PERIODS[other]) > valuation(n, PERIODS[n])
            require((b % n == 0) == (own or opposite), (p, q, n, b))
            if n == 11:
                require(opposite and not own, 11)
        print(f"p={p}, q={q}, S={s}, R={r}, gcd(pq,m)={b}")


def range_inputs():
    all_pairs = all_k()
    ks = sorted(k for k in all_pairs if k <= 100000)
    require(len(ks) == 1066 and ks ==
            [k for k in range(7, 100001, 2) if prime(2*k-1) and prime(2*k+1)], "pairs")
    ns = [2*k+i for k in ks for i in (-1, 1)]
    left = list(map(int, (HERE/"order-remaining.txt").read_text().split()))
    require(len(all_pairs) == 7369 and left == sorted(set(left) & all_pairs), "historical list")
    require(len(left) == 1304 and len(set(left).intersection(ks)) == 78, "previously undecided")
    return ks, ns, left


def direct(ns):
    # No traces or sampling here. Multiply both coefficients at every step.
    small = [n for n in ns if n <= 1000]
    for n in small:
        Q = pell(n)[1]
        step = power(ratio(3, 1, Q), 2*n, Q)
        x = ONE
        for a in range(1, n+1):
            x = mul(x, step, Q)
            require(x != ONE, (n, a))
    print(f"Direct check through n=1000 on {len(small)} indices.")


def check_rows(ns, rows):
    data = sorted((int(n), int(L), status) for n, L, status in
                  (line.split() for line in rows))
    require([n for n, L, status in data] == ns, "period coverage")
    for n, L, status in data:
        require((L-1)*(2*L-1) < n <= L*(2*L+1) and status == "separated", (n, L))
    print(f"Trace inequalities verified at all {len(ns)} supplied indices.")


def half_powers(ks, left, binary):
    cases = [k for k in left if k <= 60000]
    require(len(cases) == 10 and set(cases) <= set(ks), "half powers")
    ns = [2*k-1 for k in cases]
    lines = (HERE/"short-half.txt").read_text().splitlines()
    require([int(row.split()[0]) for row in lines] == ns, "indices")
    for row in lines:
        n, bits, x, y, verdict = row.split()
        n, bits, x, y = map(int, (n, bits, x, y))
        Q = pell_mod(n, 1 << (2*n))[1]
        require(bits == Q.bit_length() and 0 <= x < TAG and
                0 < y < TAG and verdict == "failure", row)
    require(lines[0] == "109661 139439 185648944 284434735 failure", "independent squaring")
    if binary:
        require(runs(binary, ["--half"], ns) == lines, "full half-power replay")
    require(len(left[10:]) == 1294 and left[10] == 60345 and
            sum(k < left[10] for k in ks) == 702, "coverage")
    print(f"Ten {'recomputed' if binary else 'recorded'} full half powers fail. Next k={left[10]}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--period", type=Path, help="rerun trace checks with compiled pell_lift.c")
    parser.add_argument("--half", type=Path, help="rerun full half powers with compiled pell_lift.c")
    args = parser.parse_args()
    controls()
    joint_controls()
    ks, ns, left = range_inputs()
    direct(ns)
    if args.period:
        check_rows(ns, runs(args.period, ["--period"], ns))
    half_powers(ks, left, args.half)


if __name__ == "__main__":
    main()
