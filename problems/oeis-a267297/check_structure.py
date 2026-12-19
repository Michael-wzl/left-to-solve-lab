#!/usr/bin/env python3
"""Replay the A267297 structural proofs with the lab's pinned Lean and Mathlib."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCAL = ROOT / ".local"
OMA = "d6c777118f9f5f4a2c2a7c814df451d732472696"
ATLAS = "bbef716f89863df0205ca6a4cbb8512e5c894d09"
# Dependency order, with checksums of the original upstream files.
ATLAS_FILES = {
    "ZsqrtdNormFactorization": "6e415290fe4e8d0253e46c5c8b2fa964113c5cc9f58768db0aa79dde9045137d",
    "GaussianIntPrimeBasics": "31429223ddfdaf03dbd972a0e3be1583b3dfc87421d1b690ad202a992c526f41",
    "GaussianIntSplitPrimes": "79dcd82f90c23680cacfb010405bb8898f5dc14f4c283a30be3fe124c389b9c7",
    "SumSquares/RepresentationCount": "3b005362cf8b1b6d496c597b901c6b7492031410527ccd71cb5d33a305bf5fe4",
    "JacobiTwoSquareCount": "fa5665039af9ff3a3c11172c9164c9b4dd23a3621e913bea4c0b11bf75c18353",
}


def upstream(path):
    return subprocess.check_output(
        ["git", "-C", LOCAL / "open-math-agents", "show", f"{OMA}:{path}"], text=True
    )


def atlas_source(path, digest):
    """Cache only verified upstream source. Concurrent replays publish it atomically."""
    cache = LOCAL / "research" / "oeis-a267297" / "atlas" / ATLAS / path
    if cache.exists():
        data = cache.read_bytes()
        if sha256(data).hexdigest() == digest:
            return data.decode()
    url = f"https://raw.githubusercontent.com/Deicyde/atlas-lean/{ATLAS}/{path}"
    with urlopen(url, timeout=45) as response:
        data = response.read()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected checksum for {path}")
    cache.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=cache.parent, delete=False) as tmp:
        tmp.write(data)
    os.replace(tmp.name, cache)
    return data.decode()


def audit_axioms(output, suffix):
    reports = re.findall(
        r"^'LeftToSolveLab\.A267297\.(\w+)' "
        r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        output, re.MULTILINE,
    )
    expected = re.findall(r"^#print axioms (\w+)$", suffix, re.MULTILINE)
    if not expected or sorted(name for name, _ in reports) != sorted(expected):
        raise ValueError("Missing or unexpected theorem axiom report")
    standard = {"propext", "Classical.choice", "Quot.sound"}
    for name, axioms in reports:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - standard
        if extra:
            raise ValueError(f"Additional axioms in {name}: {extra}")
    print(f"Verified {len(reports)} theorem axiom reports.")


def replay(build, certificates=False, coverage=False):
    elan = LOCAL / "elan"
    env = os.environ.copy()
    env.update(ELAN_HOME=str(elan), ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip(),
               PATH=str(elan / "bin") + os.pathsep + env["PATH"])
    lake = [str(elan / "bin" / "lake"), "-d", LOCAL / "formal-conjectures", "env"]
    # Enter the Mathlib Lake environment before prepending our temporary modules.
    lean = lake + ["sh", "-c",
                   'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"',
                   "sh", build, "-R", build]

    def compile_module(path):
        print(f"Checking {path.relative_to(build)}", flush=True)
        subprocess.run(lean + ["-o", path.with_suffix(".olean"), path], env=env, check=True)

    statement = build / "OMAStatements/S_oeis_a267297.lean"
    statement.parent.mkdir()
    statement.write_text(upstream("statements/oeis-a267297.lean"))
    compile_module(statement)

    for stem, digest in ATLAS_FILES.items():
        rel = f"MathlibExt/NumberTheory/{stem}.lean"
        path = build / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        source = atlas_source(rel, digest)
        # These tactic lemma names changed between the ATLAS and lab Mathlib versions.
        source = re.sub(r"\bite_eq_left\b", "if_pos", source)
        source = re.sub(r"\bite_eq_right\b", "if_neg", source)
        path.write_text(source)
        compile_module(path)

    proof = upstream("proofs/RefactorableNumber.no_three_consecutive_refactorable.R1.H2.lean")
    # The credited Pell proof is self-contained. The last OMA wrapper imports another problem.
    start = proof.index("/-!")
    end = proof.index("-- Credit: @MrSeizy", start)
    ljunggren = build / "LjunggrenSource.lean"
    ljunggren.write_text("import Mathlib\n\n" + proof[start:end])
    compile_module(ljunggren)

    modules = ("Multiplicity", "PellMod", "PellTrace", "PellCertificates")
    for module in modules:
        path = build / f"{module}.lean"
        shutil.copyfile(HERE / path.name, path)
        compile_module(path)
    proofs = ("StructuralResults.lean", "OddPellIndices.lean", "MultiplierTests.lean",
              "PairResidues.lean", "Synchronized.lean")
    suffix = "\n".join((HERE / name).read_text() for name in proofs)
    if certificates or coverage:
        from check_multipliers import lean_blocks

        print("Generating the finite multiplier certificates", flush=True)
        template = (HERE / "MultiplierCertificates.lean").read_text()
        suffix += "\n" + template.replace("-- INSERT CERTIFICATE BLOCKS", lean_blocks())
    if coverage:
        from check_coverage import lean_batches, lean_cases

        print("Checking coverage of all odd k through one million", flush=True)
        template = (HERE / "MillionCoverage.lean").read_text()
        template = template.replace("-- INSERT COVERAGE BATCHES", lean_batches())
        suffix += "\n" + template.replace("-- INSERT REMAINING INDICES", lean_cases())
        suffix += "\n" + (HERE / "CrossCertificates.lean").read_text()
    combined = build / "StructuralReplay.lean"
    imports = "".join(f"import {name}\n" for name in (*modules, "LjunggrenSource"))
    combined.write_text(imports + upstream("reductions/oeis-a267297.R1.lean") + "\n" + suffix)
    checked = subprocess.run(lean + [combined], env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
    print(checked.stdout, end="")
    checked.check_returncode()
    audit_axioms(checked.stdout, suffix)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates", action="store_true",
                        help="also prove the lower bound of 2,354 additional H2 cases in Lean")
    parser.add_argument("--coverage", action="store_true",
                        help="include --certificates and prove the exhaustive reduction through k=1,000,000")
    args = parser.parse_args()
    if not (LOCAL / "elan/bin/lake").is_file():
        raise SystemExit("Run ./lab setup from the repository root first.")
    with tempfile.TemporaryDirectory(prefix="a267297-structure-", dir=LOCAL) as temp:
        replay(Path(temp), args.certificates, args.coverage)
