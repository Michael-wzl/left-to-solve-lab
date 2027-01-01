#!/usr/bin/env python3
"""Verify the Gaussian criterion, sparsity controls and additional Pell cases."""
import argparse
from collections import Counter
from math import isqrt
from pathlib import Path
import re
import subprocess
import tempfile

from check_large_local import exact
from check_norm_fibers import convolve, permute, reference, verify_array
from check_norm_seven import all_k, require
from check_pell_lift import pell

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TAG = 1000000007


def lean_bridge():
    """Check the equivalence against the four exact definitions in the pinned R1."""
    from check_structure import upstream
    text = upstream("reductions/oeis-a267297.R1.lean")
    definitions = []
    for start in ("private def baseUnit ", "private def B ", "private def pellNumber ", "def H2 "):
        found = [line for line in text.splitlines() if line.startswith(start)]
        require(len(found) == 1, start)
        pos = text.index(found[0])
        end = text.index("\n\n" if start == "def H2 " else "\n", pos)
        definitions.append(text[pos:end])
    src = (HERE/"ExtraNorm.lean").read_text()
    src += "\n" + (HERE/"InteriorSquare.lean").read_text()
    previous = (HERE/"PellCertificates.lean").read_text()
    previous = previous[previous.index("namespace LeftToSolveLab.A267297"):
                        previous.index("private def index : List Bool")]
    src += "\n" + previous + "\nend LeftToSolveLab.A267297\n"
    src += "\nnamespace LeftToSolveLab.PinnedH2\n" + "\n".join(definitions)
    src += "\nend LeftToSolveLab.PinnedH2\n" + (HERE/"ExtraNormH2.lean").read_text()
    with tempfile.TemporaryDirectory(dir=ROOT/".local") as tmp:
        path = Path(tmp)/"NormBridge.lean"
        path.write_text(src)
        result = subprocess.run([ROOT/"lab", "lean", path], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    reports = re.findall(r"'LeftToSolveLab.ExtraNorm\.(\w+)' depends on axioms: \[([^\]]*)\]",
                         result.stdout)
    require(sorted(name for name, _ in reports) == sorted(re.findall(
        r"^#print axioms (\w+)$", src, re.M)), "missing axiom report")
    for name, axioms in reports:
        require(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name)


def distances(a, h, X, Y):
    W, S = 2*a*h, a*a+2*h*h
    require(a*a-2*h*h == -1 and S*S == 2*W*W+1, "Pell identities")
    t, r, z = W-Y, (S-X-Y)//2, Y-X
    require(0 < t < W-2*h*h and 0 < r and S-2*r == X+Y, "interior")
    require(X*X == 1+t*(2*W-t) and z*z == 1+4*r*(S-r), "two square tests")
    require(X*X >= 2*W and z*z >= 4*S-3, "gaps")
    # Integer versions of the two small field norms.
    require((X*X-2*t*W)**2+2*t*t == t**4+1, "quartic norm")
    require(z*z-16*r*h*h == 1-4*r-4*r*r, "quadratic norm")
    return t, r


def interior_checks():
    a, h = exact(9)
    W = 2*a*h
    rows = []
    for t in range(1, W-2*h*h):
        y = W-t
        x2 = 1+t*(2*W-t)
        x = isqrt(x2)
        if x*x == x2:
            rows.append((*distances(a, h, x, y), x, y))
    require(rows == [(10584, 453244, 240785, 2733626), (148336, 197505, 890015, 2595874),
                     (236440, 129389, 1114351, 2507770), (279315, 104889, 1206226, 2464895),
                     (394659, 56749, 1417850, 2349551), (640984, 7484, 1762705, 2103226)],
            "interior squares at 9")
    print("Full open interval at k=9 checked, six interior squares")


def gaussian_checks():
    for n, expected in [(17, [(320, 1017), (408, 985)]),
                        (19, [(985, 2378), (1703, 1930)])]:
        q = exact(n)[1]
        reps = []
        for x in range(isqrt(q//2)+1):
            y = isqrt(q-x*x)
            if y*y == q-x*x:
                reps.append((x, y))
        require(reps == expected, (n, reps))
    print("All unordered nonnegative representations at k=9 checked")

    # The Gaussian rotations use factors already known to the lab.
    shapes = [(21104948, 1338923, 850870358, 486223675),
              (16696069, -13596564, 913263067, 40469424),
              (18762283, -443852, 690247603, 427868047)]
    rows = (HERE/"ray-factors.txt").read_text().splitlines()
    ks = all_k()
    require(len(rows) == len(shapes), "rotation examples")
    note = (HERE/"extra-solutions.md").read_text()
    for line, (u, v, tx, ty) in zip(rows, shapes):
        k, n, z = map(int, line.split())
        require(k in ks and abs(n-2*k) == 1 and z == u*u+v*v, k)
        a, x = exact(k)
        y = a+(n-2*k)*x
        q = exact(n)[1]
        require(q == x*x+y*y and q % z == 0 and q > z, k)
        X, rem = divmod(x*(u*u-v*v)+2*u*v*y, z)
        Y, rem2 = divmod(y*(u*u-v*v)-2*u*v*x, z)
        require(rem == rem2 == 0 and X*X+Y*Y == q, k)
        require(sorted((abs(X), abs(Y))) != sorted((x, y)), k)
        require((X % TAG, Y % TAG) == (tx, ty), k)
        tags = [str(j).replace("-", "−") for j in (k, n, u, v, tx, ty)]
        require("| "+" | ".join(tags)+" |" in note, (k, "table mismatch"))
        # Multiplying by the opposite neighbour must also leave the standard set.
        other = a-(n-2*k)*x
        def product(s, t, b):
            return sorted((abs(s*x-t*b), abs(s*b+t*x)))
        new = product(X, Y, other)
        require(new not in (product(x, y, other), product(x, y, -other)), k)
        require(new[0]**2+new[1]**2 == exact(2*k)[1]**2+1, k)
        distances(a, x, *new)
        print("Exact new representations on one side and the product", k, n, tx, ty)


def sparse_checks():
    # With m signed Pell/companion terms one has (B^2+8)/2 <= 4*m^2+4.
    for m, g, threshold in [(5, 10, 112640), (6, 11, 585728)]:
        M = (4*m*m+4)**2
        def at_most(j):
            a, b = exact(j)
            return a <= M and 2*b*b <= (M-a)**2
        require(at_most(g) and not at_most(g+1), m)
        require((2*m+1)*2**(2*m)*g == threshold, m)
    print("Signed-term thresholds at five and six terms verified exactly")

    n, q = 17, exact(17)[1]
    unit = [(1, 0)] + [(0, 0)]*(n-1)
    ref = reference(n)
    def support(f):
        return sum(t != (0, 0) for t in f)
    def binomial(j):
        b = unit.copy()
        b[j % n] = (3, 2)
        return b
    for j in range(1, n):
        left = convolve(permute(ref, j), binomial(j))
        right = binomial(-j)
        require(left == [(q*right[i-j][0], q*right[i-j][1]) for i in range(n)], j)
        require(support(left) == 2, j)
    stats = Counter()
    rows = (HERE/"correlation-witnesses.txt").read_text().splitlines()
    require(len(rows) == 2, "array count")
    for row in rows:
        coords = list(map(int, row.split()))[5:]
        f = list(zip(coords[::2], coords[1::2]))
        verify_array(f, q)
        require(support(f) == n, "initial support")
        for j in range(1, n):
            g = convolve(f, binomial(j))
            require(support(g) == n, j)
            # Q is a harmless scale in this support comparison.
            r = convolve(f, permute(ref, j))
            require(3**((support(r)-1)//2) > n, j)
            for l in range(1, n):
                b = support(convolve(binomial(j), binomial(l)))
                h = support(convolve(g, binomial(l)))
                require(n <= 2**(h+b-2), (h, b))
                stats[b, h] += 1
    require(stats == {(3, 17): 64, (4, 17): 448}, stats)
    print("All single denominators at 17, support 2 vs 17. Two denominators", dict(stats))


def coverage(binary):
    ks = all_k()
    prev = list(map(int, (HERE/"ray-remaining.txt").read_text().splitlines()))
    left = list(map(int, (HERE/"extra-remaining.txt").read_text().splitlines()))
    rows = (HERE/"extra-fermat.txt").read_text().splitlines()
    require(len(ks) == 7369 and len(prev) == 1155 and sorted(set(prev)) == prev, "earlier list")
    require(set(prev) <= ks and len(rows) == 9, "case list")
    for k, line in zip(prev, rows):
        n, bits, tag, verdict = line.split()
        require(int(n) == 2*k-1 and int(bits) == exact(int(n))[1].bit_length(), line)
        require(0 <= int(tag) < TAG and int(tag) != 1 and verdict == "composite", line)
    if binary:
        def run(indices, code=0):
            result = subprocess.run([binary.resolve()], input="".join(f"{k}\n" for k in indices),
                                    text=True, capture_output=True)
            require(result.returncode == code, (result.stderr, result.returncode))
            return result.stdout.splitlines()
        for k in (9, 15, 21, 69, 75, 135, 651):
            n = 2*k-1
            q = pell(n)[1]
            residue = pow(2, q-1, q)
            flag = "inconclusive" if residue == 1 else "composite"
            expected = f"{n} {q.bit_length()} {residue % TAG} {flag}"
            require(run([k], int(residue == 1)) == [expected], k)
        require(run(prev[:len(rows)]) == rows, "large Fermat replay")
    require(left == prev[len(rows):] and left[0] == 95649, "updated cases")
    require(sum(k < left[0] for k in ks) == 1027 and len(ks)-len(left) == 6223, "coverage")
    print("Nine exact Fermat tests", "recomputed" if binary else "read from file")
    print("Coverage", len(ks)-len(left), "of", len(ks), "remaining", len(left), "first", left[0])


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", action="store_true", help="also check the exact upstream H2 bridge")
    ap.add_argument("--fermat", type=Path, help="compiled check_extra_norm.c for a full replay")
    args = ap.parse_args()
    interior_checks()
    gaussian_checks()
    sparse_checks()
    coverage(args.fermat)
    if args.lean:
        lean_bridge()
