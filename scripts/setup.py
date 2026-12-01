"""Prepare the pinned Left to Solve checker and its local Lean dependencies."""

import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LOCAL = ROOT / ".local"
CHECKER = LOCAL / "open-math-agents"
FC = LOCAL / "formal-conjectures"
CHECKER_URL = "https://github.com/lefttosolve2/open-math-agents.git"
CHECKER_REV = "d6c777118f9f5f4a2c2a7c814df451d732472696"
SAMPLE = "oeis-a167481"
SPARSE_PATHS = [
    "/tools/", "/VERIFY.md", "/LICENSE", "/NOTICE", "/.gitignore",
    "/data/catalog.json", "/data/extra.json", "/data/extra2.json",
    "/data/extra3.json.gz", "/data/placeholders.json", "/content/proposals/",
    f"/proofs/{SAMPLE}.lean", f"/statements/{SAMPLE}.lean",
]


def run(*args, cwd=ROOT):
    subprocess.run(args, cwd=cwd, check=True)


def install_elan():
    if (LOCAL / "elan/bin/elan").is_file():
        return
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        raise SystemExit("This bootstrap installs elan for Apple Silicon macOS.")
    name = "elan-aarch64-apple-darwin.tar.gz"
    url = f"https://github.com/leanprover/elan/releases/download/v4.5.0/{name}"
    digest = "168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6"
    with tempfile.TemporaryDirectory(dir=LOCAL) as temp:
        archive = Path(temp) / name
        run("curl", "-fsSL", "--retry", "2", "-o", archive, url)
        if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
            raise SystemExit("elan archive checksum mismatch")
        run("tar", "-xzf", archive, "-C", temp, "elan-init")
        run(Path(temp) / "elan-init", "-y", "--no-modify-path", "--default-toolchain", "none")


def checkout(path, url, revision, sparse_paths=()):
    """Fetch one revision. A repeated setup keeps existing build products."""
    if not (path / ".git").is_dir():
        path.mkdir(parents=True, exist_ok=True)
        run("git", "init", "-q", cwd=path)
        run("git", "remote", "add", "origin", url, cwd=path)
    head = subprocess.run(
        ["git", "rev-parse", "--verify", "HEAD"], cwd=path, capture_output=True, text=True
    )
    if head.returncode == 0:
        if head.stdout.strip() != revision:
            raise SystemExit(f"{path.name} already contains a different revision.")
        return
    if sparse_paths:
        run("git", "config", "remote.origin.promisor", "true", cwd=path)
        run("git", "config", "remote.origin.partialclonefilter", "blob:none", cwd=path)
        run("git", "sparse-checkout", "set", "--no-cone", *sparse_paths, cwd=path)
    options = ["--filter=blob:none"] if sparse_paths else []
    run("git", "fetch", "--no-tags", "--depth=1", *options, "origin", revision, cwd=path)
    run("git", "checkout", "-q", "--detach", revision, cwd=path)


def prepare_mathlib():
    # The checker accepts "import Mathlib", so the full import must elaborate offline.
    probe = ["lake", "env", "lean", "--stdin"]
    source = "import Mathlib\nexample : (3 : ℕ) + 4 = 7 := by norm_num\n"
    compiled = FC / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
    if not compiled.is_file() or subprocess.run(
        probe, cwd=FC, input=source, text=True, capture_output=True
    ).returncode:
        run("lake", "exe", "cache", "get", cwd=FC)
        subprocess.run(probe, cwd=FC, input=source, text=True, check=True)
    # The extracted libraries suffice for later checks. Remove compressed duplicates.
    archives = Path(os.environ["MATHLIB_CACHE_DIR"])
    if next(archives.glob("*.ltar"), None) is not None:
        run("lake", "exe", "cache", "clean!", cwd=FC)


def main():
    if os.environ.get("ELAN_HOME") != str(LOCAL / "elan"):
        raise SystemExit("Run ./lab setup from the lab repository.")
    LOCAL.mkdir(exist_ok=True)
    checkout(CHECKER, CHECKER_URL, CHECKER_REV, SPARSE_PATHS)
    upstream = json.loads((CHECKER / "data/catalog.json").read_text())["meta"]
    checkout(FC, upstream["upstream"], upstream["upstreamCommit"])
    toolchain = (FC / "lean-toolchain").read_text().strip()
    if toolchain != (ROOT / "lean-toolchain").read_text().strip():
        raise SystemExit("The lab and official checker specify different Lean versions.")
    install_elan()
    run("elan", "toolchain", "install", toolchain)
    manifest = json.loads((FC / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        checkout(FC / manifest["packagesDir"] / package["name"], package["url"], package["rev"])
    prepare_mathlib()


if __name__ == "__main__":
    main()
