#!/usr/bin/env python3
"""Check the two half-power components, the 1301 certificate and long-period controls."""
import argparse
from math import gcd, prod
from pathlib import Path

from check_h2_candidates import prime_table
from check_large_local import exact
from check_norm_seven import (DELTA, ONE, all_k, epsilon, local, power, predict,
                              prime, ratio, require)
from check_paired_seven import TAG, runs
from check_pell_lift import mul
from check_period_gap import local_half

HERE = Path(__file__).resolve().parent
CUT = 32_000_000
R93 = 21_494_743_413_605_524_661
# Full prime powers of e up to the underlying prime cutoff, excluding 3 and 5.
PARTS = ((13**2, 61, 5021, 45697, 3272609),
         (19, 59, 2339, 22307, 66923, 6090499, 31954001))


def blocks(k):
    a, h = exact(k)
    p, q = 2*k-1, 2*k+1
    eta = epsilon(p)
    F = a*h - (1+eta)//2
    G = F+1
    require(epsilon(q) == -eta and F % (p*q) == 0, k)
    if eta == -1:
        rows = [(p, h, 2*h-a), (q, a, a+h)]
    else:
        rows = [(p, a-h, a), (q, a+2*h, h)]
    require(rows[0][1]*rows[1][1] == F and rows[0][2]*rows[1][2] == G, k)
    for n, f, g in rows:
        Q = exact(n)[1]
        eps = epsilon(n)
        B, C = (f, g) if n == p else (g, f)
        require(Q == 2*f*g+eps == B*B+(C-B)**2, n)
        require(2*B**2-4*B*C+C**2 == eps, n)
        require(f % n == 0 and gcd(f, g) == 1 and (G-1) % f == G % g == 0, n)
        require(((1 if n == p else 2)*g*g-eps) % n == 0, n)
        yield n, Q, f, g, F, G


def controls(ks):
    passes = []
    for k in sorted(x for x in ks if x <= 300):
        for n, Q, f, g, F, G in blocks(k):
            w = ratio(3, 1, Q)
            U, V = power(w, G, Q), power(w, F, Q)
            H = power(w, f*g, Q) == ONE
            require(H == (power(U, f, Q) == power(V, g, Q) == ONE), n)
            if H:
                passes.append(n)
                j = predict(n)[1]
                require(power(U, f//n, Q) == power(DELTA, j*pow(g, -1, n) % n, Q), n)
    require(passes == [29, 41, 101, 523], passes)
    print("Full half passes at k <= 300", passes)

    count = 0
    for row in (HERE/"gap-pairs.txt").read_text().splitlines():
        k, n, z, y = map(int, row.split())
        if k > 5000:
            continue
        _, Q, f, g, _, _ = list(blocks(k))[int(n > 2*k)]
        for m in (z, y):
            require(Q % m == 0 and 1 < m < Q, n)
            for sign in (-1, 1):
                t = Q//m
                eps = epsilon(n)
                D = sign*(m+eps*t)-2
                for B, C, a, b in [(f, g, 2, 1), (g, f, 1, 2)]:
                    if n > 2*k:
                        a, b = b, a
                    L = gcd(B, m-sign)
                    require((t-eps*sign) % L == 0, n)
                    U = 2*eps*(B//L)**2
                    V = ((sign*m-1)//L)*((eps*sign*t-1)//L)
                    R = a*U**2-4*U*V+b*V**2
                    require(R and R*L**4 == 4*eps*B**2+4*eps*B*(2*B-b*C)*D+b*D**2, n)
                    require(L**4 <= Q*(8+14*abs(D)) and L**5 < 32*Q*Q, n)
                    count += 1
    require(count > 0, count)
    print("Signed factor and quadratic form checks", count)


def joint_control(ks):
    # Alternative residues at k=15, including the case n | e on the upper side.
    require(15 in ks, 15)
    (_, P, _, _, F, G), (_, Q, _, _, _, _) = blocks(15)
    D = P*Q
    m = D//61
    require(Q == 61*1301*3272609 and gcd(m, 61) == 1, Q)
    chi = tuple((v+(u-v)*m*pow(m, -1, 61)) % D for v, u in zip(ONE, DELTA))
    w0 = power(ratio(42255, 19297, D), 2, D)
    F0 = F
    for n in (29, 31):
        while F0 % n == 0:
            F0 //= n
    require(F0 == 1930075 and 31**2 == gcd(F, 31**3), F)
    for flag, a in enumerate([w0, mul(chi, w0, D)]):
        require((a[0]**2-2*a[1]**2) % D == 1, flag)
        Y = power(a, G*F0, D)
        for n, q, s, factors, j in [(29, P, 256094725, [5, 5, 113, 269, 337], 27),
                                    (31, Q, 21, [3, 7], 0)]:
            e = (q-epsilon(n))//(2*n)
            require(prod(factors) == s and all(prime(t) for t in factors), s)
            require(power(a, e, q) == power(DELTA, j, q) and power(a, n*e, q) == ONE, n)
            require(power(a, n*s, q) == ONE, s)
            for ell in set(factors):
                require(power(a, n*s//ell, q) not in (ONE, (q-1, 0)), ell)
            require(power(Y, n, q) == ONE, n)
        for z, j in [(P, 15), (61, 26 if flag else 11), (1301, 11), (3272609, 11)]:
            require((Y[0] % z, Y[1] % z) == power(DELTA, j, z), (flag, z))
    print("Joint control at k=15, same signed periods and half powers, different upper ratios")


def prime93():
    # At each step every prime divisor is 1 modulo d > sqrt(x).
    require(prime(17_463_548_653), "base prime")
    for d, x in [(17_463_548_653, 82_672_090_052_328_941),
                 (82_672_090_052_328_941, R93)]:
        require((x-1) % d == 0 and d*d > x and pow(2, x-1, x) == 1
                and gcd(pow(2, (x-1)//d, x)-1, x) == 1, x)


def lower651(ks):
    require(651 in ks, 651)
    n, Q, f, g, F, G = next(blocks(651))
    e = f//n*g
    w = ratio(3, 1, Q)
    require(n == 1301 and predict(n) == (405, 448, 386) and e % n == 386, n)
    require(power(w, e, Q) == power(DELTA, 448, Q) and power(w, n*e, Q) == ONE, n)
    require(g % n == 51 and f//n % n == 1130 and (448*pow(g, -1, n)) % n == 570, n)
    U = power(w, G, Q)
    require(power(U, f//n, Q) == power(DELTA, 570, Q), n)
    require(power(w, n*e//15, Q) == ONE and e % 15 == 0 and e % 2 == 1, n)

    def forced(chunk):
        require(chunk > 1 and e % chunk == 0, chunk)
        x, y = power(w, n*e//chunk, Q)
        require(gcd(Q, x-1, y) == 1, ("unforced", chunk))

    prime93()
    smooth = prime_table(CUT)
    floors, chunks = [], []
    for i, (part, removed, ranks, bits) in enumerate([
            (f//n, 5, [93, 217, 651], [65, 230, 458]),
            (g, 3, [50, 130, 650], [51, 111, 563])]):
        for v in PARTS[i]:
            ell = 13 if v == 13**2 else v
            require(smooth[ell] and part % v == 0, v)
            forced(ell)
        rest, rem = divmod(part, removed*prod(PARTS[i]))
        require(rem == 0 and rest % 2, i)
        bound = prod(PARTS[i])
        for d, length in zip(ranks, bits, strict=True):
            # P_d for the first list, A_d for the second.
            chunk = gcd(rest, exact(d)[1-i])
            require(chunk.bit_length() == length and gcd(chunk, prod(chunks)) == 1, d)
            chunks.append(chunk)
            if d == 93:
                require(chunk == R93, d)
            forced(chunk)
            bound *= R93 if d == 93 else CUT
            rest //= chunk
        require(rest == 1, i)
        floors.append(bound)
    rough = prod(chunks)
    for p in range(2, CUT+1):
        if smooth[p]:
            require(rough % p, p)
    require(floors[0] > 10**53 and floors[1] > 10**52 and
            prod(floors) > 4*10**105 and prod(floors)**5 > Q, floors)
    print("1301, strict component and product lower bounds", *floors, prod(floors))


def lower_period(n, Q, step):
    # The auxiliary divisor checked by example999 forces step | s.
    # A signed return at step*i requires the scalar at 2*n*step*i to be 1.
    w = ratio(3, 1, Q)
    u = power(w, 2*n*step, Q)
    last = CUT//step
    first = last//2+1
    prev, cur = (power(u, i, Q)[0] for i in (first-1, first))
    twice = 2*u[0] % Q
    for i in range(first, last+1):
        require(cur != 1, (n, i*step))
        prev, cur = cur, (twice*cur-prev) % Q
    require(prev == power(u, last, Q)[0] and cur == power(u, last+1, Q)[0], n)


def example999(ks):
    require(999 in ks, 999)
    rows = [(1997, 11981, 1769, 12029929, 502), (1999, 767617, 1406, 2254873, 188)]
    for (n, Q, f, g, F, G), (nn, z, b, y, step) in zip(blocks(999), rows, strict=True):
        w = ratio(3, 1, Q)
        C, j, e = predict(n)
        require(n == nn and C and e and j*pow(e, -1, n) % n == b, n)
        require(local(n, z) is not None and local_half(n, z), z)
        require(local(n, y) == step and not local_half(n, y), y)
        for a in [g, G]:
            x1, y1 = power(w, a, Q)
            x2, y2 = power((x1, y1), n, Q)
            x3, y3 = power(DELTA, b*a % n, Q)
            require(gcd(Q, x2-1, y2) == z and gcd(Q, x1-x3, y1-y3) == 1, n)
        x, y0 = power(w, f*g, Q)
        require(gcd(Q, x-1, y0) == z, n)
        lower_period(n, Q, step)
        print("Projected discrepancy at", n, "local pass at", z, "signed period above", CUT)


def progression(ks):
    for ell, d in [(13, 7), (61, 31), (19, 20), (22307, 52), (29, 5), (33461, 13)]:
        require(prime(ell) and exact(d)[1] % ell == 0 and
                all(exact(i)[1] % ell for i in range(1, d)), ell)
    rows = [(651, 1303, 690589), (168609, 337219, 11800911461201),
            (339171, 678341, 551545500281), (507129, 1014257, 217050997),
            (676389, 1352779, 32585740553)]
    possible = []
    for k in sorted(ks):
        sign = 1 if k % 4 == 1 else -1
        j = k+sign
        classes = (k+sign*651) % 169260 == 0
        require(classes == (k % 651 == 0 and j % 65 == 0), k)
        if classes:
            possible.append(k)
    require(possible == [row[0] for row in rows], possible)
    for k, n, z in rows:
        m, rem = divmod(z-epsilon(z), n)
        C, j, e = predict(n)
        require(abs(2*k-n) == 1 and not rem and C and e, k)
        b = j*pow(e, -1, n) % n
        w = ratio(3, 1, z)
        require(local(n, z) and not local_half(n, z) and power(w, n*m, z) == ONE
                and power(w, m, z) != power(DELTA, b*m % n, z), k)
    print("Inert four-prime pattern, possible k through one million, each excluded", possible)


def coverage(ks, half):
    old = list(map(int, (HERE/"determinant-remaining.txt").read_text().split()))
    require(len(old) == 1168 and old == sorted(set(old)) and set(old) <= ks, "prior list")
    cases = old[:3]
    ns = [2*k-1 for k in cases]
    rows = (HERE/"blocks-half.txt").read_text().splitlines()
    require(cases == [87969, 88461, 88881] and len(rows) == len(ns), cases)
    for n, row in zip(ns, rows, strict=True):
        nn, bits, x, y, label = row.split()
        require(int(nn) == n and int(bits) == exact(n)[1].bit_length() and
                0 <= int(x) < TAG and 0 <= int(y) < TAG and label == "none-pass", row)
    if half:
        test = []
        for n in [17, 29, 1301, 1303, 1997, 1999]:
            Q = exact(n)[1]
            x, y = power(ratio(3, 1, Q), (Q-epsilon(n))//2, Q)
            d = gcd(Q, x-1, y)
            state = "none-pass" if d == 1 else "full-pass" if d == Q else "partial"
            test.append(f"{n} {Q.bit_length()} {x%TAG} {y%TAG} {state}")
        require(runs(half, ["--half"], [int(r.split()[0]) for r in test]) == test, test)
        require(runs(half, ["--half"], ns) == rows, "GMP half powers")
    print("Three full half powers", "recomputed" if half else "read from file", cases)
    exclusions = set(cases)
    lines = (HERE/"blocks-factors.txt").read_text().splitlines()
    require(len(lines) == 7, lines)
    for line in lines:
        k, n, z = map(int, line.split())
        require(k in old and k not in exclusions and abs(n-2*k) == 1, line)
        m, rem = divmod(z-epsilon(z), n)
        require(not rem and 2**30 <= m < 2**31, line)
        o = local(n, z)
        C, j, e = predict(n)
        require(o and C and e, line)
        b = j*pow(e, -1, n) % n
        w = ratio(3, 1, z)
        require(power(w, n*m, z) == ONE and power(w, m, z) != power(DELTA, b*m % n, z)
                and not local_half(n, z), line)
        print("New ratio witness, k n z m signed-local-period b", k, n, z, m, o, b)
        exclusions.add(k)
    remaining = sorted(set(old)-exclusions)
    require(len(ks) == 7369 and len(remaining) == 1158 and remaining[0] == 90375 and
            sum(k < remaining[0] for k in ks) == 975, "coverage")
    require(remaining == list(map(int, (HERE/"blocks-remaining.txt").read_text().split())),
            "remaining")
    print("Reusing prior checks, excluded", len(ks)-len(remaining),
          "of", len(ks), "remaining", len(remaining))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--half", type=Path, help="recompute the three full powers with check_large_local")
    args = parser.parse_args()
    ks = all_k()
    controls(ks)
    joint_control(ks)
    lower651(ks)
    progression(ks)
    example999(ks)
    coverage(ks, args.half)


if __name__ == "__main__":
    main()
