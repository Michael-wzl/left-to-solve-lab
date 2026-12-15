#!/usr/bin/env python3
"""Construct the exhaustive R1.H2 certificate. Lean checks the gaps and all positive witnesses."""
import argparse
from pathlib import Path
import subprocess
import sys

from check_multipliers import LIMIT, collect, old_survivors, pell_mod, prime_table, trace

HERE = Path(__file__).resolve().parent
WIDE = HERE / "wide-factors.txt"
# The two earlier interval factors are from PellCertificates.lean. The last
# row extends a consecutive interval found by the two main sieve passes.
EXTRA = [
    (138789, 277577, 5209924320637),
    (139371, 278741, 76831488554477),
    (358575, 717151, 193749370998077),
]


def initial_rows():
    primes = prime_table(12*LIMIT+1)
    rows = {}
    for k in range(9, LIMIT+1, 6):
        p, s = 2*k-1, 2*k+1
        if not (primes[p] and primes[s]):
            continue
        if primes[4*k+1]:
            rows[k] = (s, 4*k+1)
        elif primes[12*k-7] and pell_mod(p, 12*k-7)[1] == 0:
            rows[k] = (p, 12*k-7)
        else:
            rows[k] = (0, 0)
    if {k for k, (_, q) in rows.items() if not q} != set(old_survivors(primes)):
        raise ValueError("Disagreement on Robbins/Sun survivors")
    for k, n, q in collect()[0]:
        if rows[k] != (0, 0):
            raise ValueError(f"Repeated small factor at {k}")
        rows[k] = (n, q)
    return rows


def scan(binary, lo, hi, keys):
    inp = "".join(f"{k}\n" for k in keys)
    data = subprocess.check_output([binary, str(lo), str(hi)], text=True, input=inp)
    triples = [tuple(map(int, line.split())) for line in data.splitlines()]
    if [k for k, n, q in triples] != keys:
        raise ValueError("The scanner omitted or reordered a candidate")
    return triples


def repeat_search(binary, rows, cached):
    todo = [k for k, (_, q) in rows.items() if not q]
    found = []
    for lo, hi in ((1024, 2**20), (2**20, 2**23)):
        run = scan(binary, lo, hi, todo)
        hits = [(k,n,q) for k,n,q in run if q]
        found.extend(hits)
        todo = [k for k,n,q in run if not q]
        print(f"Through multiplier {hi:,} found {len(hits):,} further divisors.", file=sys.stderr)
    if sorted(found) != cached:
        raise ValueError("Search disagrees with the stored factors")
    if scan(binary, 2**23, 2**30, [358575]) != [EXTRA[-1]]:
        raise ValueError("Interval endpoint witness differs")


def build_rows(binary=None):
    rows = initial_rows()
    factors = [tuple(map(int, r.split())) for r in WIDE.read_text().splitlines()]
    if binary is not None:
        repeat_search(binary.resolve(), rows, factors)
    for k, n, q in factors + EXTRA:
        if rows.get(k) != (0, 0) or n not in (2*k-1, 2*k+1):
            raise ValueError(f"Unexpected witness at {k}")
        if not 1024*n+1 < q <= (2**30)*n+1:
            raise ValueError(f"Bad divisor size at {k}")
        if pell_mod(n, q)[1] != 0 or trace(n, -6, q) != 2:
            raise ValueError(f"Failed modular cross-check at {k}")
        rows[k] = (n, q)
    return rows


def lean_batches():
    """Generate only numerical data, with small windows for kernel reduction."""
    rows = build_rows()
    names, declarations = [], []
    for a in range(1, 166667, 1000):
        b = min(a+1000, 166667)
        name = f"window{a}"
        names.append(name)
        vs = ", ".join(f"({k//6},{n},{q})" for k,(n,q) in rows.items() if a <= k//6 < b)
        declarations.append(f"private noncomputable def {name} : Batch := ({a},{b},[{vs}])")
    for part in range(4):
        group = names[part*42:(part+1)*42]
        declarations.append(f"private noncomputable def series{part} := [{', '.join(group)}]")
    declarations.append("private noncomputable def windows := series0 ++ series1 ++ series2 ++ series3")
    return "\n".join(declarations)


def published_cases():
    """Only accept integers from the public list. Lean proves equality to the computed list."""
    return [int(line) for line in (HERE / "remaining-k.txt").read_text().splitlines()]


def lean_cases():
    ks = published_cases()
    blocks = [str(ks[i:i+48]) for i in range(0, len(ks), 48)]
    return "([" + ",\n".join(blocks) + "] : List (List ℕ)).flatten"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", type=Path, help="also rerun the search with this compiled scan_factors binary")
    parser.add_argument("--list", action="store_true", help="print just the remaining k values, one per line")
    args = parser.parse_args()
    rows = build_rows(args.scan)
    residual = [k for k, (_, q) in rows.items() if not q]
    small = [k for k in residual if k <= 10000]
    rest = [k for k in residual if k > 10000]
    if rest != published_cases():
        raise ValueError("Public list does not match the remaining indices")
    if args.list:
        print(*rest, sep="\n")
        return
    print(f"Ordinary twin-index pairs: {len(rows):,}")
    print(f"Proper divisors: {len(rows)-len(residual):,}")
    print(f"Cases assigned to the Lean Fermat check: {len(small)}")
    print(f"Remaining after both steps: {len(rest):,}")
    print(f"First remaining index: {rest[0]:,}")
    print("Run check_structure.py --coverage to verify the complete reduction in Lean.")


if __name__ == "__main__":
    main()
