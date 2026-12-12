"""Optional check in a pre-built OpenAI checkout. Writes only to this project."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import MODULES, TOOLCHAIN

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("openai_lean", type=Path, help="the lean/ directory in the pinned checkout")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    lib = args.openai_lean.resolve(strict=True)
    if (lib / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise SystemExit("Wrong upstream toolchain")
    revision = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"],
                                       text=True).strip()
    if revision != PIN:
        raise SystemExit("Expected OpenAI revision " + PIN)
    for m in MODULES:
        if m.startswith("OAI/"):
            f = m + ".lean"
            if (ROOT / f).read_text(encoding="utf-8") != (lib / f).read_text(encoding="utf-8"):
                raise SystemExit("Different OpenAI source: " + f)
    base = lib / ".lake" / "build" / "lib" / "lean"
    for m in ["OAI/NumberTheory/Transcendence/Proofs/HoffmanBasis",
              "OAI/NumberTheory/Catalan/Estimates/Contract",
              "OAI/NumberTheory/Transcendence/Curves/Integrals/Systems",
              "OAI/NumberTheory/Transcendence/Curves/GM/Galois"]:
        if not (base / (m + ".olean")).exists():
            raise SystemExit("Build upstream first. Missing " + m)
    pkgs = lib / ".lake" / "packages"
    here = ROOT / ".checks"
    here.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=here) as td:
        paths = [td, str(base)]
        paths.extend(str(p) for p in pkgs.glob("*/.lake/build/lib/lean") if p.is_dir())
        env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_PATH=os.pathsep.join(paths))
        def run(*argv):
            r = subprocess.run([args.lean, *argv], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            print(r.stdout, end="", flush=True)
            if r.returncode or "sorryAx" in r.stdout or "declaration uses 'sorry'" in r.stdout:
                raise SystemExit(r.returncode or 1)
            return r.stdout
        if "version 4.34.1," not in run("--version"):
            raise SystemExit("Wrong Lean version")
        local = [m for m in MODULES if m.startswith("Catalan")]
        for m in local + ["upstream/Orientation", "upstream/WithOpenAI"]:
            dest = Path(td) / (m + ".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            print(m, flush=True)
            run("-j3", "-o", str(dest), m + ".lean")
        print("Adapter compiled. A normalized curve and its comparison identities remain hypotheses.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
