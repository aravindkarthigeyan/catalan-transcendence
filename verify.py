"""Compile from source against an already built, pinned mathlib, without network access."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = [
    "OAI/NumberTheory/Catalan/Estimates/Contract",
    "OAI/NumberTheory/Transcendence/Basic",
    "OAI/NumberTheory/Transcendence/MatrixApprox/Defs",
    "OAI/NumberTheory/Transcendence/Drive/AGL",
    "OAI/NumberTheory/Transcendence/Torsion/ZHat",
    "OAI/NumberTheory/Transcendence/Arith/Galois",
    "OAI/NumberTheory/Transcendence/Arith/AlgHeight/Defs",
    "OAI/NumberTheory/Transcendence/Drive/Defs",
    "OAI/NumberTheory/Transcendence/MixedTate/LoopD/Qual",
    "OAI/NumberTheory/Transcendence/Groups/RSys/Matrix",
    "OAI/NumberTheory/Transcendence/Groups/RSys/Block",
    "OAI/NumberTheory/Transcendence/Drive/Operations",
    "OAI/NumberTheory/Transcendence/Shared/Logs",
    "OAI/NumberTheory/Transcendence/Shared/ModCyc",
    "OAI/NumberTheory/Transcendence/PadicLogarithms/Kummer",
    "OAI/NumberTheory/Transcendence/PadicLogarithms/LogData",
    "Catalan/Series",
    "Catalan/Sign",
    "Catalan/Embedding",
    "Catalan/Orbit",
    "Catalan/Dyadic",
    "Catalan/Bridge",
    "Catalan/Frame",
    "Catalan/Force",
    "Catalan/Lower",
    "Catalan/Comparison",
    "Catalan/Gaussian",
    "Catalan/Kummer",
    "Catalan/Blocks",
    "Catalan/Assembly",
    "Catalan/Words",
    "Catalan/Boundary",
    "Catalan/Derivative",
    "Catalan/Arc",
    "Catalan/Holonomy",
    "Catalan/Iterated",
    "Catalan",
]
TOOLCHAIN = "leanprover/lean4:v4.34.1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", type=Path, help="Lake packages directory with mathlib and its dependencies")
    parser.add_argument("--lean", default="lean", help="Lean executable or elan proxy")
    parser.add_argument("--output", type=Path, default=ROOT / ".checks" / "verify")
    args = parser.parse_args()
    deps = args.packages.resolve(strict=True)
    lib = deps / "mathlib"
    if (lib / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise SystemExit("Use the mathlib revision from lakefile.toml.")
    if (lib / ".git").exists():
        rev = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True).strip()
        if rev != MATHLIB:
            raise SystemExit("Wrong mathlib commit: " + rev)
        print("mathlib", rev, flush=True)
    out = args.output.resolve()
    here = [out]
    for dep in sorted(deps.iterdir()):
        build = dep / ".lake" / "build" / "lib" / "lean"
        if build.is_dir():
            here.append(build)
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_PATH=os.pathsep.join(map(str, here)))
    sys.stdout.reconfigure(encoding="utf-8")
    def run(*argv):
        p = subprocess.run([args.lean, *argv], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        if p.stdout:
            print(p.stdout, end="", flush=True)
        if p.returncode:
            raise SystemExit(p.returncode)
        return p.stdout
    if "version 4.34.1," not in run("--version"):
        raise SystemExit("Incorrect Lean version.")
    modules = list(MODULES)
    sources = {str(f.relative_to(ROOT).with_suffix("").as_posix()) for folder in ("Catalan", "OAI")
               for f in (ROOT / folder).rglob("*.lean")}
    if sources | {"Catalan"} != set(modules):
        raise SystemExit("Unexpected source inventory. Check MODULES before verification.")
    for mod in modules:
        file = mod + ".lean"
        dst = out / (mod + ".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        digest = hashlib.sha256((ROOT / file).read_bytes()).hexdigest()
        print(file, digest, flush=True)
        msg = run("-j3", "-o", str(dst), file)
        if "sorryAx" in msg or "declaration uses 'sorry'" in msg:
            raise SystemExit("Incomplete proof detected.")
        if mod == "Catalan":
            for phrase in ("CatalanProof.transcendental_catalan_series", "HasCatalanFrame",
                           "CatalanProof.catalan_integral_identity", "LoopD.DQual",
                           "CatalanProof.transcendental_of_path_comparison", "PathComparison",
                           "LogVertex principalLog", "Drive.Closure"):
                if phrase not in msg:
                    raise SystemExit("Missing statement or hypothesis: " + phrase)
            for name in ("catalan_integral_identity", "transcendental_of_path_comparison",
                         "transcendental_catalan_series", "transcendental_of_comparison"):
                if (f"'CatalanProof.{name}' depends on axioms: " +
                        "[propext, Classical.choice, Quot.sound]") not in msg:
                    raise SystemExit("Unexpected axiom report for " + name)
    print("PASS: conditional targets. The explicit hypotheses remain visible above.")
    print("Use upstream/check_full.py for the geometric comparison and full theorem.")


if __name__ == "__main__":
    main()
