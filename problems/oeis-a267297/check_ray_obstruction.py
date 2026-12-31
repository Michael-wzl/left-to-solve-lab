#!/usr/bin/env python3
"""Exact checks for the norm equations in ray-obstruction.md. No third-party modules."""
import argparse
from collections import Counter
from math import isqrt, prod
from pathlib import Path

from check_h2_candidates import prime_table
from check_large_local import exact
from check_norm_seven import (DELTA, ONE, all_k, epsilon, local, pell_mod, power,
                              predict, prime, quotient, ratio, require)
from check_pell_lift import mul
from check_rank_obstruction import factors

HERE = Path(__file__).resolve().parent


# For ell=p^a use Phi_(8ell) = sum_{0<=i<p} (-1)^i X^(4i*ell/p).
# The conductor parameter is prime except for the control at 19^2.
def reduce_poly(a, ell, mod=0):
    a = list(a)
    p = 19 if ell == 19**2 else ell
    step = 4*(ell//p)
    d = step*(p-1)
    for i in range(len(a)-1, d-1, -1):
        c = a[i]
        if c:
            for j in range(1, p):
                a[i-step*j] += c if j % 2 else -c
    a = (a[:d]+[0]*d)[:d]
    return tuple(x % mod if mod else x for x in a)


def action(a, b, ell):
    m = 8*ell
    out = [0]*m
    for j, x in enumerate(a):
        out[j*b % m] += x
    return reduce_poly(out, ell)


def product(a, b, ell, mod=0):
    out = [0]*(len(a)+len(b)-1)
    for j, x in enumerate(a):
        if x:
            for i, y in enumerate(b):
                out[i+j] += x*y
    return reduce_poly(out, ell, mod)


def exp7(a, k, ell):
    y = (1,)
    for bit in bin(k)[2:]:
        y = product(y, y, ell, 7)
        if bit == "1":
            y = product(y, a, ell, 7)
    return y


def kernel(ell):
    return [a for a in range(1, 8*ell, 2) if (a*epsilon(a)) % ell == 1]


def jacobi(ell, z):
    # Split examples. Sum chi(t)chi(1-t) by symmetry.
    p = 19 if ell == 19**2 else ell
    m = 8*ell
    k, rem = divmod(z-1, m)
    require(not rem and prime(z), z)
    for r in range(2, z):
        rt = pow(r, k, z)
        if pow(rt, m//2, z) != 1 and pow(rt, m//p, z) != 1:
            break
    residue = {pow(rt, j, z): j for j in range(m)}
    require(len(residue) == m, z)
    counts = [0]*m
    for t in range(2, (z+1)//2):
        counts[residue[pow(t*(1-t) % z, k, z)]] += 2
    counts[residue[pow(pow(4, -1, z), k, z)]] += 1
    require(sum(counts) == z-2, z)
    J = reduce_poly(counts, ell)
    require(product(J, action(J, -1, ell), ell) == reduce_poly([z], ell), z)
    out = (1,)
    for b in kernel(ell):
        out = product(out, action(J, b, ell), ell)
    return out


def ratio17(rho):
    # X -> 2 modulo 17, so theta -> 11. Here zeta=X^8, lambda=zeta-1.
    ell = 17
    f = sum(c*pow(2, j, ell) for j, c in enumerate(rho))
    df = sum(j*c*pow(2, j, ell) for j, c in enumerate(rho))
    d = -11*df*pow(8*f, -1, ell) % ell
    # R=Q*zeta^(-1)*(delta-zeta)/(delta-zeta^(-1)), modulo 7.
    # Cross multiply before raising to the character exponent.
    delta = [-3]+[0]*(8*ell-1)
    delta[ell] = delta[-ell] = -2
    top, bot = delta.copy(), delta.copy()
    top[8] -= 1
    bot[-8] -= 1
    top = product(top, [0]*(8*ell-8)+[1], ell, 7)
    require(exact(ell)[1] % 7 == 1, ell)
    h = (7**8+1)//ell
    lhs = product(exp7(rho, h, ell), exp7(bot, h*d, ell), ell, 7)
    rhs = exp7(top, h*d, ell)
    require(lhs != rhs, "no discrepancy at 17")
    i = next(i for i in range(len(lhs)) if lhs[i] != rhs[i])
    print("17, derivative d and first differing coefficient", d, i, lhs[i], rhs[i])


def examples(generate=False):
    lines = []
    if not generate:
        rows = (HERE/"ray-witnesses.txt").read_text().splitlines()
        require(len(rows) == 3, rows)
    for j, (ell, k, n, z) in enumerate([(5, 15435, 30871, 1234841),
                                         (11, 141, 281, 9198817), (17, 9, 17, 137)]):
        require(k in all_k() and abs(n-2*k) == 1 and local(n, z) is not None, n)
        require(ell == n or ell in set(fixed(n, z)), (n, z, ell))
        if generate:
            a = jacobi(ell, z)
        else:
            r, s, *a = map(int, rows[j].split())
            a = tuple(a)
            require((r, s) == (ell, z), (r, s))
        require(len(a) == 4*(ell-1) and all(action(a, b, ell) == a for b in kernel(ell)), ell)
        require(product(a, action(a, -1, ell), ell) == reduce_poly([z**4], ell), (z, a))
        M = exact(n)[1] if ell != 11 else exact(n)[1]*exact(n+2)[1]
        require(M % z == 0 and M % 7 == 1, n)
        rho = tuple(c*pow(M//z, 2, 7) % 7 for c in a)
        if ell == 17:
            ratio17(tuple(c*(M//z)**2 for c in a))
        else:
            h = (7**((ell-1)//2)+1)//ell
            out = exp7(rho, h, ell)
            require(out != reduce_poly([1], ell) and exp7(out, ell, ell) == reduce_poly([1], ell), ell)
            require(power(ratio(3, 1, z), (z-1)//ell, z) != ONE, z)
            print(ell, "nonidentity at power", h, "mod 7", out)
        lines.append(" ".join(map(str, (ell, z, *a))))
    return lines


def inert_control(ell, z):
    # A separate quadratic-field Jacobi sum. X^8 is zeta_ell.
    require(z % 8 == 5 and (z+1) % ell == 0 and prime(z), z)
    m = 8*ell
    k = (z*z-1)//m
    for t in range(1, z):
        u = power((t, 1), k, z)
        if power(u, m//2, z) != ONE and power(u, 8, z) != ONE:
            break
    residue = {power(u, j, z): j for j in range(m)}
    require(len(residue) == m, (ell, z))
    counts = [0]*m
    for a in range(z):
        for b in range(z):
            if not b and a in (0, 1):
                continue
            x = mul((a, b), (1-a, -b), z)
            counts[residue[power(x, k, z)]] += 1
    J = reduce_poly(counts, ell)
    require(action(J, z, ell) == J, z)
    require(product(J, action(J, -1, ell), ell) == reduce_poly([z*z], ell), z)
    outside = next(a for a in kernel(ell) if a not in (1, z % m))
    R = product(J, action(J, outside, ell), ell)
    require(all(action(R, a, ell) == R for a in kernel(ell)), z)
    require(product(R, action(R, -1, ell), ell) == reduce_poly([z**4], ell), z)
    val = residue_test(R, ell)
    # When ell is the Pell index here, delta must also be included in the twist.
    e = ell*ell-1
    d = power(DELTA, e, ell*ell)[1]//ell
    c = power(ratio(3, 1, ell*ell), e, ell*ell)[1]//ell
    t = (-c*pow(d, -1, ell)) % ell
    v = mul(ratio(3, 1, z), power(DELTA, t, z), z)
    trivial = val == reduce_poly([1], ell)
    require(trivial == (power(v, (z+1)//ell, z) == ONE), (ell, z))
    return trivial


def residue_test(R, ell):
    """Evaluate (2) at every prime above 7, without choosing a residue embedding."""
    f = next(i for i in range(1, ell) if pow(7, i, ell) == 1)
    y = (1,)
    for a in range(1, ell):
        b = 1+8*((a-1)*pow(8, -1, ell) % ell)
        y = product(y, exp7(action(R, b, ell), pow(a, -1, ell), ell), ell, 7)
    return exp7(y, (7**f-1)//ell, ell)


def higher_control():
    # The modified input w^19 passes all first-level 19th-power tests.
    n, z = 19, 179057
    R = n*n
    require(n*n*496 == z-1 and 37*z == exact(n)[1] and predict(n)[2] == 1, z)
    for r in (37, z):
        S = r-epsilon(r)
        u = power(ratio(3, 1, r), n, r)
        require(power(u, S//n, r) == ONE and power(DELTA, n, r) == ONE, r)
    require(power(ratio(3, 1, z), n*496, z) == (19601, 13860), z)
    require(power(DELTA, (z-1)//n, z) == ONE, z)

    # Exact norm in the larger cyclotomic field, then relative norm modulo 7.
    a = jacobi(R, z)
    require(all(action(a, b, R) == a for b in kernel(R)), R)
    require(product(a, action(a, -1, R), R) == reduce_poly([z**4], R), R)
    y = (1,)
    for t in range(n):
        y = product(y, action(a, 1+8*n*t, R), R, 7)
    require(all(not c or i % n == 0 for i, c in enumerate(y)), R)
    Y = y[::n]
    require(product(Y, action(Y, -1, n), n, 7) == reduce_poly([pow(z, 4*n, 7)], n), n)
    # chi_(w^19,361)(a) = chi_(w,19)(Norm(a)). The delta twist is
    # invisible at z for 19th powers. The residue in (2) detects the result.
    val = residue_test(Y, n)
    require(val != reduce_poly([1], n) and exp7(val, n, n) == reduce_poly([1], n), n)
    first = next((i, c) for i, c in enumerate(val) if i and c)
    require(first == (8, 3), first)
    for m in (19, R):
        W = sum(pow(a*epsilon(a), -1, m) for a in range(1, 4*m, 2) if a % n)
        require(W % n == power(DELTA, n+1, R)[1]//n != 0, m)
    print("Level 361, relative norm test, first nonconstant coefficient", first)


def slope_control():
    """Lift both twists and check the predicted difference for both neighbours."""
    for k in (9, 21, 51, 651):
        p, q = 2*k-1, 2*k+1
        require(k in all_k(), k)
        D = exact(p)[1]*exact(q)[1]
        N, A, B, radix = 1, 0, 0, 1
        rows = []
        for n in (p, q):
            Q = exact(n)[1]
            _, j, e = predict(n)
            b = j*pow(e, -1, n) % n
            f = power(DELTA, n*n-1, n*n)[1]//n
            require(f == 4*epsilon(n)*e % n, n)
            a, R = 0, 1
            while R*n <= Q+1:
                R *= n
                modulus = n*R
                v = mul(ratio(3, 1, modulus), power(DELTA, a, modulus), modulus)
                u, t = power(v, n*n-1, modulus)
                require(u == 1 and t % R == 0, (n, R))
                a += (-t//R * pow(f, -1, n) % n)*(R//n)
            A += (a-A)*pow(N, -1, R) % R * N
            B += (b-B)*pow(radix, -1, n) % n * radix
            radix *= n
            N *= R
            rows.append((n, n*R, b))
        c = radix*N*pow(radix*N, -1, 14*D)
        require(c % (14*D) == 1 and c % (radix*N) == 0, k)
        for n, modulus, b in rows:
            v = mul(ratio(3, 1, modulus), power(DELTA, A, modulus), modulus)
            require(power(v, n*n-1, modulus) == ONE, n)
            require(ratio(c, 1, modulus) == (modulus-1, 0), n)
            _, _, e = predict(n)
            diff = -3*quotient(n, 2, -3)[1]*pow(2*epsilon(n)*e, -1, n) % n
            require(B % n == b and (A+B) % n == diff, n)
        require(ratio(c, 1, D) == (D-3, D-2), k)
    print("Predicted slope and full lifts at k=9,21,51,651")


def local_controls():
    # Check the two quadratic-form rules separately from reciprocity.
    limit = 200_000
    sieve = prime_table(limit)

    def forms(d):
        return {x*x+d*y*y: (x, y) for y in range(1, isqrt(limit//d)+1)
                for x in range(1, isqrt(limit-d*y*y)+1) if sieve[x*x+d*y*y]}

    gaussian, other = forms(1), forms(2)
    split = 0
    for z in range(5, limit+1, 4):
        if not sieve[z]:
            continue
        X, Y = gaussian[z]
        qr = pow(z, 3, 7) == 1
        require(X*X+Y*Y == z, z)
        w = ratio(3, 1, z)
        require((power(w, (z-epsilon(z))//2, z) == ONE) == qr, z)
        if z % 8 == 1:
            split += 1
            a, b = other[z]
            # For arbitrary z the correct input here is w*delta.
            require((power(mul(w, DELTA, z), (z-1)//4, z) == ONE) ==
                    (a*b % 7 == 0), (z, a, b))
    print("Quadratic and quartic local checks", len(gaussian), split)

    for k, n, x, y, c in [(21, 43, 99202067, 2635690, 1), (9, 19, 945091, 250416, 2)]:
        Q = exact(n)[1]
        require(k in all_k() and epsilon(n) == -1 and
                (Q == x*x+49*y*y if c == 1 else Q**2 == 49*x*x+2*y*y), n)
        require(power(ratio(3, 1, Q), (Q+1)//2, Q) != ONE, n)
    require(37*179057 == exact(19)[1] and
            all(prime(z) and pow(z, 3, 7) == 1 for z in (37, 179057)), 19)
    print("Binary form witnesses at 43 and 19")
    for ell in (5, 11, 97, 107):
        rank = next(i for i in range(1, ell+2) if pell_mod(i, ell)[1] == 0)
        require(prime(ell) and rank == {5: 3, 11: 12, 97: 48, 107: 108}[ell], ell)
        require(next(i for i in range(1, ell) if pow(7, i, ell) == 1) == ell-1, ell)
    for i in range(1, 11):
        t = 2**i
        a = exact(t)[0]
        c = 4*a*a-3
        require(a*c == exact(3*t)[0] and c % 7 == 5, i)
        if i > 1:
            require(c % 3 != 0, i)
    for ell in range(5, 1001):
        if not prime(ell) or ell == 7:
            continue
        r = power(DELTA, ell-1 if epsilon(ell) == 1 else ell+1, ell**2)
        weight = sum(pow(a*epsilon(a), -1, ell) for a in range(1, 4*ell, 2)
                     if a % ell) % ell
        require(r == (1, weight*ell), ell)
        require((weight == 0) == (pell_mod(ell-epsilon(ell), ell**2)[1] == 0), ell)
    print("Pell and harmonic identities through 1000")
    print("Inert character controls", [(p, z, inert_control(p, z))
          for p, z in [(5, 29), (5, 109), (5, 149), (11, 109), (19, 37)]])


def detects(z, d):
    S = z-epsilon(z)
    return S % d == 0 and power(ratio(3, 1, z), S//d, z) != ONE


def fixed(n, z):
    if epsilon(n) == -1:
        if detects(z, 2):
            yield 2
        if detects(z, 4):
            yield 4
    elif detects(z, 5):
        yield 5
    for ell in (11, 97, 107):
        if detects(z, ell):
            yield ell


def eligible(n, z):
    for ell, _ in factors((z-epsilon(z))//(2*n)):
        if ell < 5 or ell == 7 or (pell_mod(n, ell)[1]-epsilon(n)) % ell == 0:
            continue
        if not detects(z, ell) or pell_mod(ell-epsilon(ell), ell**2)[1] == 0:
            continue
        yield ell


def old_data(ks):
    data = set()
    for name in ["gap-pairs", "gap-factors", "long-factors", "integral-factors",
                 "order-factors", "wide-factors", "paired-opposite", "blocks-factors"]:
        for line in (HERE/(name+".txt")).read_text().splitlines():
            k, n, z, *rest = map(int, line.split())
            for y in [z]+(rest if name == "gap-pairs" else []):
                data.add((k, n, y))
    labels = {k: set() for k, n, z in data}
    wide = set()
    primes = set()
    for k, n, z in data:
        require(k in ks and abs(n-2*k) == 1 and z > 1 and z % 8 in (1, 5)
                and pell_mod(n, z)[1] == 0, (k, n, z))
        # Any prime dividing z divides P_n, hence is of the form 2in +/- 1.
        for j in range(1, (isqrt(z)+1)//(2*n)+1):
            require(z % (2*j*n-1) and z % (2*j*n+1), (k, n, z))
        labels[k].update(fixed(n, z))
        for ell in eligible(n, z):
            wide.add(k)
            primes.add(ell)
    binary = {k for k, rows in labels.items() if rows & {2, 4}}
    odd = {k for k, rows in labels.items() if rows & {5, 11, 97, 107}}
    covered = binary | odd
    require((len(data), len(labels), len(binary), len(odd), len(covered), len(wide),
             len(wide | binary), len(primes)) == (9160, 5286, 2664, 1424, 3481, 4331, 4922, 1681),
            "witness counts")
    print("Previous data, distinct divisors and k", len(data), len(labels))
    print("Binary, fixed odd, union, all eligible odd, final union", len(binary), len(odd),
          len(covered), len(wide), len(wide | binary))
    print("Fixed tests by k", Counter(j for rows in labels.values() for j in rows))
    for n, zs in [(29, [44560482149]), (31, [61, 1301, 3272609])]:
        Q = exact(n)[1]
        require(prod(zs) == Q and all(prime(z) and not list(fixed(n, z)) for z in zs), n)
        require((power(ratio(3, 1, Q), (Q-epsilon(n))//2, Q) == ONE) == (n == 29), n)
    require(3299 in list(eligible(31, 3272609)), 31)
    print("k=15 passes the fixed tests, fails at ell=3299")


def coverage(ks):
    old = list(map(int, (HERE/"blocks-remaining.txt").read_text().split()))
    require(sum(200_000 < k <= 340_000 for k in old) == 187, "search range")
    require(len(old) == 1158 and old == sorted(set(old)) and set(old) <= ks, "prior list")
    gaussian = {239121: (1338923, -21104948), 324171: (18762283, -443852)}
    hits = set()
    for line in (HERE/"ray-factors.txt").read_text().splitlines():
        k, n, z = map(int, line.split())
        require(k in old and 200_000 < k <= 340_000 and k not in hits and abs(n-2*k) == 1, line)
        m, rem = divmod(z-epsilon(z), n)
        require(not rem and 2**29 <= m < 2**30 and local(n, z), line)
        w = ratio(3, 1, z)
        if k in gaussian:
            require(epsilon(n) == -1 and detects(z, 2), n)
            u, v = gaussian[k]
            require(u*u+v*v == z, z)
            a, h = exact(k)
            B = a+(n-2*k)*h
            # (u-iv)^2 (h+iB)/z = X+7Yi.
            X, r1 = divmod((u*u-v*v)*h+2*u*v*B, z)
            Y, r2 = divmod((u*u-v*v)*B-2*u*v*h, 7*z)
            require(r1 == r2 == 0 and X*X+49*Y*Y == exact(n)[1], n)
        else:
            require(k == 305535 and (z-1) % 11 == 0 and detects(z, 11), n)
        C, j, e = predict(n)
        require(C and e, n)
        b = j*pow(e, -1, n) % n
        require(power(w, n*m, z) == ONE and power(w, m, z) != power(DELTA, b*m % n, z), n)
        print("New exclusion k n z m b", k, n, z, m, b)
        hits.add(k)
    require(hits == set(gaussian) | {305535}, hits)
    remaining = sorted(set(old)-hits)
    require(remaining == list(map(int, (HERE/"ray-remaining.txt").read_text().split())), "new list")
    require(len(ks) == 7369 and len(remaining) == 1155 and remaining[0] == 90375 and
            sum(k < remaining[0] for k in ks) == 975, "coverage")
    print("Including previous checks, excluded", len(ks)-len(remaining), "of", len(ks))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true",
                        help="recompute Jacobi sums independently of the saved coefficients")
    args = parser.parse_args()
    ks = all_k()
    local_controls()
    higher_control()
    slope_control()
    lines = examples(args.regenerate)
    require(lines == (HERE/"ray-witnesses.txt").read_text().splitlines(), "witness data")
    old_data(ks)
    coverage(ks)


if __name__ == "__main__":
    main()
