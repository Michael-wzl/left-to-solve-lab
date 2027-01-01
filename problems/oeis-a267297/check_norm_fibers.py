#!/usr/bin/env python3
"""Check the smaller norm equation, its two coordinates and the counting identities."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from pathlib import Path
from check_norm_seven import (DELTA, ONE, all_k, epsilon, local, pell_mod,
                              power, predict, prime, quotient, ratio, require)
from check_large_local import exact
from check_pell_lift import mul
from check_ray_obstruction import action, kernel, product, reduce_poly

HERE = Path(__file__).resolve().parent


def jacobi_half(n, R, z):
    # X = primitive 8R-th root, theta = X^R + X^-R, zeta_R = X^8.
    m, h = 8*R, 4*R-1
    d = 1 if z % 8 == 1 else 2
    require(prime(z) and z % 4 == 1 and (z-epsilon(z)) % R == 0, (R, z))
    k = (z**d-1)//m
    counts, earlier = [0]*m, [0]*m
    if d == 1:
        for t in range(2, z):
            r = pow(t, k, z)
            if pow(r, m//2, z) != 1 and pow(r, m//n, z) != 1:
                break
        log = {pow(r, j, z): j for j in range(m)}
        require(len(log) == m, (R, z))
        for t in range(2, z):
            i, j = log[pow(t, k, z)], log[pow(1-t, k, z)]
            counts[i] += 1 if j % 2 == 0 else -1
            earlier[(i+j) % m] += 1
        shift = log[pow(4, k, z)]
    else:
        for t in range(1, z):
            r = power((t, 1), k, z)
            if power(r, m//2, z) != ONE and power(r, m//n, z) != ONE:
                break
        log = {power(r, j, z): j for j in range(m)}
        require(len(log) == m, (R, z))
        for a in range(z):
            for b in range(z):
                if b == 0 and a in (0, 1):
                    continue
                i = log[power((a, b), k, z)]
                j = log[power((1-a, -b), k, z)]
                counts[i] += 1 if j % 2 == 0 else -1
                earlier[(i+j) % m] += 1
        shift = log[power((4, 0), k, z)]
    J = reduce_poly(counts, R)
    require(J == reduce_poly(earlier[-shift:]+earlier[:-shift], R), (R, z))
    require(action(J, h, R) == action(J, z, R) == J, (R, z))
    require(product(J, action(J, -1, R), R) == reduce_poly([z**d], R), (R, z))
    if d == 1:
        g = next(t for t in kernel(R) if t not in (1, h))
        A = product(J, action(J, g, R), R)
    else:
        A = J
    require(all(action(A, t, R) == A for t in kernel(R)), (R, z))
    require(product(A, action(A, -1, R), R) == reduce_poly([z*z], R), (R, z))
    arr = lift_array(combined(counts, g, R) if d == 1 else ring(counts, R), R, z)
    require(poly(arr) in (A, tuple(-x for x in A)), (R, z))
    return arr


def deriv(a, n):
    # Use X^8=1 at the expansion point. Take the ratio of
    # the linear and constant terms, in F_n[X]/(X^4+1).
    v = [sum(x*(-1)**(i//4) for i, x in enumerate(a) if i % 4 == j) % n
         for j in range(4)]
    t = [sum(i*x*(-1)**(i//4) for i, x in enumerate(a) if i % 4 == j) % n
         for j in range(4)]
    require(v[0] and v[1:] == [0]*3 and t[0] == t[2] == 0 and
            (t[1]+t[3]) % n == 0, (v, t))
    return -2*epsilon(n)*t[1]*pow(8*v[0], -1, n) % n


def ring(f, R):
    # Z[x]/(x^(4R)+1) includes all odd conductors 8r with r | R.
    return [sum((-1)**(i//(4*R))*f[i] for i in range(j, len(f), 4*R)) for j in range(4*R)]


def combined(counts, g, R):
    c = ring(counts, R)
    d = [0]*(8*R)
    for j, v in enumerate(c):
        d[j*g % (8*R)] += v
    d = ring(d, R)
    prod0 = [0]*(8*R)
    for i, v in enumerate(c):
        if v:
            for j, w in enumerate(d):
                prod0[i+j] += v*w
    return ring(prod0, R)


def lift_array(raw, R, z):
    # X^R = eta, X^8 = T. Reduce in Z[eta][T]/(T^R-1).
    res = [[0]*4 for _ in range(R)]
    for i, v in enumerate(raw):
        a, b = (i*R) % 8, i*pow(8, -1, R) % R
        res[b][a % 4] += v if a < 4 else -v
    require(all(x[2] == 0 and x[1] == -x[3] for x in res), R)
    sign = 1 if sum(x[0] for x in res) > 0 else -1
    arr = [(sign*x[0], sign*x[1]) for x in res]
    verify_array(arr, z)
    return arr


def verify_array(a, q):
    R = len(a)
    require(sum(x for x, _ in a) == q, q)
    require(all(a[-i] == (x, -y) for i, (x, y) in enumerate(a)), R)
    for t in range(R):
        require(sum(x*a[(i+t) % R][0]+2*y*a[(i+t) % R][1]
                    for i, (x, y) in enumerate(a)) == (q*q if t == 0 else 0), (R, t))


def poly(a):
    R = len(a)
    c = [0]*(8*R)
    for j, (x, y) in enumerate(a):
        c[j*8] += x
        c[(j*8+R) % (8*R)] += y
        c[(j*8-R) % (8*R)] += y
    return reduce_poly(c, R)


def convolve(a, b):
    R = len(a)
    c = [[0, 0] for _ in range(R)]
    for i, (u, v) in enumerate(a):
        for j, (x, y) in enumerate(b):
            t = c[(i+j) % R]
            t[0] += u*x+2*v*y
            t[1] += u*y+v*x
    return list(map(tuple, c))


def permute(a, r):
    # r=0 uses the rational solution, otherwise T -> T^r.
    N = len(a)
    if not r:
        return [(sum(x for x, y in a), 0)]+[(0, 0)]*(N-1)
    return [a[(j*pow(r, -1, N)) % N] for j in range(N)]


def moment(a):
    q = sum(x for x, _ in a)
    R = len(a)
    return -2*sum(j*y for j, (_, y) in enumerate(a))*pow(q, -1, R) % R


def trace_moment(a, n, q):
    """-theta/(R/n) times the primitive trace of T f'(T) / f(T)."""
    R = len(a)
    C = convolve([(j*x, j*y) for j, (x, y) in enumerate(a)],
                 [(x, -y) for x, y in a])
    x = n*C[0][0]-sum(s for s, _ in C[::R//n])
    y = n*C[0][1]-sum(t for _, t in C[::R//n])
    require(x % R == 0, (n, q, x))
    return -2*y*pow(q*q, -1, R) % R


def at_seven(arr, n):
    """Evaluate the character B_3 at once in all factors of F_7[T]/Phi_R."""
    R = len(arr)
    h = R//n
    def reduce(v):
        return tuple((v[i]-v[R-h+i % h]) % 7 for i in range(R-h))+(0,)*h

    def mul7(u, v):
        # Kronecker substitution. No digit can reach 2^32.
        require(36*R < 2**32, R)
        def pack(a):
            return int.from_bytes(b''.join(x.to_bytes(4, 'little') for x in a), 'little')
        raw = (pack(u)*pack(v)).to_bytes(8*R, 'little')
        c = [int.from_bytes(raw[j:j+4], 'little') for j in range(0, len(raw), 4)]
        return reduce([c[j]+c[j+R] for j in range(R)])

    one = (1,)+(0,)*(R-1)
    def pow7(u, k):
        out = one
        for bit in bin(k)[2:]:
            out = mul7(out, out)
            if bit == "1":
                out = mul7(out, u)
        return out

    f = next(i for i in range(1, R) if pow(7, i, R) == 1)
    remaining = {j for j in range(R) if j % n}
    prod0 = one
    while remaining:
        b = min(remaining)
        remaining.difference_update(b*pow(7, j, R) % R for j in range(f))
        v = [0]*R
        for j, (x, y) in enumerate(arr):
            v[j*b % R] = (x-3*y) % 7
        prod0 = mul7(prod0, pow7(reduce(v), pow(b, -1, R)))
    val = pow7(prod0, (7**f-1)//R)
    # T is primitive of order R in each residue field.
    hits = [j for j in range(R) if val == reduce([0]*j+[1]+[0]*(R-1-j))]
    require(len(hits) == 1, (n, R, hits))
    return hits[0]


def reference(n):
    # R_0 at the n-th roots. The zero-th power is (1,0) exactly.
    a = [(exact(n-2)[1], 0)]
    for j in range(1, n):
        x, y = exact(j-1) if j > 1 else ONE
        u, v = exact(n-1-j) if j < n-1 else ONE
        a.append((2*(x*u-2*y*v), 2*(y*u-x*v)))
    q = exact(n)[1]
    verify_array(a, q)
    require(moment(a) == 1 and trace_moment(a, n, q) == n-1, n)
    return a


def canonical17(q):
    n = 17
    root = reference(n)
    require(at_seven(root, n) == 11, "reference")
    seen = {tuple(permute(root, 0))}
    for j in range(1, 9):
        expanded = set(seen)
        for a in seen:
            for b in (permute(root, j), permute(root, -j)):
                raw = convolve(a, b)
                require(all(x % q == y % q == 0 for x, y in raw), "divisibility")
                expanded.add(tuple((x//q, y//q) for x, y in raw))
        seen = expanded
    require(len(seen) == 3**8, len(seen))
    counts = Counter()
    for a in seen:
        verify_array(a, q)
        m = moment(a)
        require(trace_moment(a, n, q) == -m % n, m)
        # Compare directly with the predicted T^(11*m) modulo Phi_17 and 7.
        # Here ord_17(7)=16, so B_3 has a single prime in the product.
        v = tuple((x-3*y) % 7 for x, y in a)
        require(pow_cyclic(v, (7**16-1)//17) == monomial(17, 11*m % 17), m)
        counts[m] += 1
    print("Canonical arrays at 17, total and zero first moment", len(seen), counts[0])
    return seen


def monomial(n, j):
    return (6,)*(n-1) if j == n-1 else tuple(int(i == j) for i in range(n-1))


def pow_cyclic(v, e):
    # Independent polynomial path for prime length 17. Pack digits in base 1024.
    n = len(v)
    require(36*n < 1024, n)
    mask = (1 << (10*n))-1

    def pack(u):
        return sum(x << (10*i) for i, x in enumerate(u))

    def times(a, b):
        x = a*b
        x = (x & mask)+(x >> (10*n))
        return pack(((x >> (10*i)) & 1023) % 7 for i in range(n))

    a, b = 1, pack(v)
    while e:
        if e % 2:
            a = times(a, b)
        e //= 2
        b = times(b, b)
    c = [(a >> (10*i)) & 1023 for i in range(n)]
    return tuple((x-c[-1]) % 7 for x in c[:-1])


def shifted17(canonical, a, q):
    # Multiply every reference array by A_137/137. Keep every integral result.
    seen, counts, violations = set(), Counter(), set()
    for c in canonical:
        raw = convolve(c, a)
        if any(x % 137 or y % 137 for x, y in raw):
            continue
        arr = tuple((x//137, y//137) for x, y in raw)
        require(arr not in canonical and arr not in seen, "extra array")
        verify_array(arr, q)
        seen.add(arr)
        counts[moment(arr)] += 1
        if moment(arr) == 0:
            require(at_seven(arr, 17) == 14, "shifted residue")
            for b in range(1, 17):
                perm = tuple(permute(arr, b))
                require(moment(perm) == 0 and perm not in canonical, b)
                v = [(x-3*y) % 7 for x, y in perm]
                require(pow_cyclic(v, (7**16-1)//17) == monomial(17, 14*b % 17), b)
                violations.add(perm)
    require(len(seen) == 2**4*3**4 and counts[0] == 77 and len(violations) == 1232, counts)
    print("Extra arrays at 17, zero moment, discrepancies with conjugates",
          len(seen), counts[0], len(violations))


def verify17():
    n, q = 17, 137*8297
    require(q == exact(n)[1] and all(prime(z) for z in (137, 8297)), q)
    a, b = [jacobi_half(n, n, z) for z in (137, 8297)]
    require((moment(a), moment(b), at_seven(a, n), at_seven(b, n)) == (16, 7, 3, 12), n)
    canonical = canonical17(q)
    shifted17(canonical, a, q)
    image = set()
    rows = []
    for i in range(n):
        for j in range(n):
            arr = convolve(permute(a, i), permute(b, j))
            verify_array(arr, q)
            f = poly(arr)
            require(product(f, action(f, -1, n), n) == reduce_poly([q*q], n), (i, j))
            d, v = trace_moment(arr, n, q), at_seven(arr, n)
            require(d == (i+10*j) % n == -deriv(f, n) % n, (i, j))
            require(v == (3*i+12*j) % n, (i, j))
            image.add((d, v))
            if (d, v) in [(0, 1), (1, 0)]:
                require(tuple(arr) not in canonical, (i, j))
                rows.append(" ".join(map(str, [n, d, v, i, j]+[x for p in arr for x in p])))
    require(len(image) == n*n and len(rows) == 2, len(image))
    require(rows == (HERE/"correlation-witnesses.txt").read_text().splitlines(), rows)
    lean = (HERE/"NormFibers.lean").read_text()
    for i, row in enumerate(rows, start=1):
        src = lean.split(f"private def arr{i} : ", 1)[1].split(":=", 1)[1].strip().splitlines()[0]
        require([x for t in literal_eval(src) for x in t] == list(map(int, row.split()[5:])), i)
    # Check that the full half power really fails, despite the witness.
    require(power(ratio(3, 1, q), (q-1)//2, q) != ONE, q)
    print("All 289 distinct (D_R, B_3 exponent) values at 17 verified")


def verify19():
    n, R, q = 19, 19**2, 37*179057
    require(q == exact(n)[1] and all(prime(z) for z in (37, 179057)), q)
    a = jacobi_half(n, R, 179057)
    b = [(0, 0)]*R
    b[::n] = jacobi_half(n, n, 37)
    require((moment(a), trace_moment(a, n, 179057), at_seven(a, n)) == (228, 228, 239), R)
    require((moment(b), trace_moment(b, n, 37), at_seven(b, n)) == (190, 171, 57), n)
    c = convolve(a, permute(b, 5))
    verify_array(c, q)
    require((trace_moment(c, n, q), at_seven(c, n)) == (0, 163), n)
    # An alternate lift polynomial for the same value at zeta_361.
    # Add (1+theta)*T^2*Phi_361. The trace uses the inverse at the primitive roots.
    f = c.copy()
    for j in range(2, R, n):
        x, y = f[j]
        f[j] = (x+1, y+1)
    require(poly(c) == poly(f) and trace_moment(f, n, q) == 0, n)
    require(power(ratio(3, 1, q), (q+1)//2, q) != ONE, q)
    print("19^2 trace, embedded solution, lift independence and residue verified")


def exceptional():
    n, q, other = 31, exact(31)[1], exact(29)[1]
    require(15 in all_k() and predict(n)[2] == 0, n)
    require(q == 61*1301*3272609 and other == 44560482149 and prime(other), q)
    require((epsilon(other)*other) % n == n-1 and power(DELTA, 30, n*n) == ONE, n)
    for z, u, b in [(61, 2, 8), (1301, 42, 1), (3272609, 105568, 30)]:
        require(prime(z) and z-epsilon(z) == n*u and u % n and u % 29, z)
        require(power(DELTA, n, z) == ONE and power(DELTA, u, z) != ONE, z)
        require(power(ratio(3, 1, z), u, z) == power(DELTA, b*u, z), z)
    require(power(ratio(3, 1, q), (q-epsilon(n))//2, q) != ONE, q)
    print("Exceptional 31, all three slopes and depths verified")


def count_controls():
    # Count signed sums directly and check the Fourier bounds by squaring.
    for n in range(13, 300, 2):
        if not prime(n):
            continue
        d = (n-1)//2
        t = 0
        ref = shifted = [1]+[0]*(n-1)
        for j in range(1, d+1):
            E = sum((j+i*n) % 8 in (1, 7) for i in range(4))
            t += E != 1
            ref = [ref[i]+ref[i-j]+ref[(i+j) % n] for i in range(n)]
            shifts = range(3) if E == 1 else range(2)
            shifted = [sum(shifted[(i-b*j) % n] for b in shifts) for i in range(n)]
        require(t == (d+1)//2 and sum(ref) == 3**d, n)
        require(n*ref[0] == 3**d+(n-1)*(-1)**(d-n//3), n)
        L = 2**t*3**(d-t)
        require(sum(shifted) == L and (n-1)**2*(2**n+1) < 3**n, n)
        require(all((n*c-L)**2*3**n <= L**2*(n-1)**2*(2**n+1) for c in shifted), n)
    print("Reference counts and shifted bounds verified for primes 13 through 293")


def ideal_counts():
    # At 17 with f=1 this is the local ideal count for each actual prime.
    # The other rows exercise the formula on abstract cyclic groups.
    for n, m, f, mult in [(17, 17, 1, 1), (17, 289, 1, 1), (19, 19, 2, 3),
                           (19, 361, 3, 1), (23, 23, 4, 2)]:
        h = mult*(m-m//n)//2
        counts = [1]+[0]*(m-1)
        for b in [j for j in range(1, (m+1)//2) if j % n]*mult:
            counts = [sum(counts[(i-2*t*b) % m] for t in range(-f, f+1))
                      for i in range(m)]
        A = (2*f+1)**h
        kappa = (1 if pow(2*f+1, (n-1)//2, n) == 1 else -1)**(2*h//(n-1))
        require(sum(counts) == A and all(
            m*x == A+kappa*(m*int(i == 0)-1) for i, x in enumerate(counts)), (m, f))
        if m == 17:
            require(counts == [385]+[386]*16, "local ideals at 17")
    bound = (1-Fraction(16, 6561))**4*Fraction(288, 289)*Fraction(16, 17)
    require(bound > Fraction(928, 1000), bound)
    print("Local ideal counts and uniform lower bound checked", bound)


def spot_tests():
    # Verify that the proposed formula sends the two different local bases
    # to the same relation in the norm-one group, using direct powering.
    rows = [(9, 17, 137), (9, 17, 8297), (9, 19, 37), (9, 19, 179057),
            (69, 137, 149057), (75, 151, 105097), (135, 271, 78049),
            (231, 461, 14753), (231, 463, 85193)]
    ks = all_k()
    for k, n, z in rows:
        require(k in ks and abs(n-2*k) == 1 and local(n, z), (n, z))
        R, u = 1, z-epsilon(z)
        while u % n == 0:
            R *= n
            u //= n
        f = jacobi_half(n, R, z)
        d, b = trace_moment(f, n, z), at_seven(f, n)
        require(d == (n*epsilon(R)-epsilon(R//n))*moment(f) % R, (R, z))
        _, _, e = predict(n)
        y = -8*epsilon(n)*e*d % R
        x = (2*b+quotient(n, 3, 2)[1]*pow(2*epsilon(n)*e, -1, n)*y) % R
        require(y and y*n % R == 0, (R, z))
        # Use the chosen reduction of theta and zeta_n to check the
        # absolute exponent of each symbol, including the sign.
        deg = 1 if z % 8 == 1 else 2
        m = 8*R
        exp = (z**deg-1)//m
        for i in range(2 if deg == 1 else 1, z):
            gen = power((i, deg-1), exp, z)
            if power(gen, m//2, z) != ONE and power(gen, m//n, z) != ONE:
                break
        a, c = power(gen, R, z)
        l, t = power(gen, 7*R, z)
        theta = ((a+l) % z, (c+t) % z)
        require(mul(theta, theta, z) == (2, 0), (R, z))
        W = sum(pow(i*epsilon(i), -1, R) for i in range(1, 4*R, 2) if i % n) % R
        require(W % n == 4*e % n, n)
        for v, observed in [(DELTA, y), (ratio(3, 1, z), x)]:
            vec = ((v[0]+v[1]*theta[0]) % z, v[1]*theta[1] % z)
            lead = power(vec, (z**deg-1)//R, z)
            expected = power(lead, (2//deg)*W*pow(2, -1, R) % R, z)
            require(expected == power(gen, 8*observed, z), (R, z, v, observed))
        print("Absolute symbol check n R z, exponents", n, R, z, x, y)


def large_pair():
    k, n = 23529, 47057
    require(k in all_k() and predict(n)[2] == 5174, k)
    slopes = []
    for z, b in [(2164621, 20764), (4423357, 26373)]:
        require(local(n, z) and (z-epsilon(z)) % (n*n), z)
        base = ratio(3, 1, z)
        require(power(base, 2162, z) == power(DELTA, 2*b, z), z)
        exponent = (pell_mod(n, 2*(z-epsilon(z)))[1]-epsilon(n))//2
        require(power(base, exponent, z) == ONE, z)
        slopes.append(b*pow(1081, -1, n) % n)
    require(slopes[0] != slopes[1], n)
    print("Two locally passing primes at 47057, slopes", slopes)


if __name__ == "__main__":
    verify17()
    verify19()
    exceptional()
    count_controls()
    ideal_counts()
    spot_tests()
    large_pair()
