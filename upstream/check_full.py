"""Check the geometric comparison or the complete theorem with pinned OpenAI sources."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import MATHLIB, MODULES, TOOLCHAIN

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
GEOMETRY = "upstream/CatalanCurve"
FULL = "upstream/WithOpenAI"
# In lexicographic order concatenate the UTF-8 encodings of the relative POSIX
# file name, NUL, source with LF line endings and no trailing LFs, and NUL.
DIGEST = {
    GEOMETRY: "9512cda3975d0a3a8216ee8788c94a5c52e20c5107e4f53ef78d10780c6ea21f",
    FULL: "e1de274623519a72dac86b860ca4782546beb6a229708b4ff774e3e5d3875d7f",
}
IMPORTS = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?"
    r"((?:OAI|Catalan|upstream)(?:\.\w+)*)\b", re.M)
AUDIT = {
    GEOMETRY: ("pathComparison_exists", "transcendental_catalan_of_openai"),
    FULL: ("transcendental_catalan", "transcendental_odd_square_sum"),
}


def revision(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()


def sources(lib, target, snapshot):
    """Read the one-import-per-line headers used in this source set."""
    graph, roots, upstream = {}, {}, {}
    pending = [target]
    while pending:
        module = pending.pop()
        if module in graph:
            continue
        file = module + ".lean"
        external = module.startswith("OAI/")
        base = lib if external else ROOT
        if snapshot and module in MODULES and not (base / file).is_file():
            base = ROOT
        if not (base / file).is_file():
            raise SystemExit(f"Missing source: {base / file}")
        source = (base / file).read_text(encoding="utf-8")
        if external:
            upstream[file] = source.rstrip("\n")
            if module in MODULES and (ROOT / file).read_text(encoding="utf-8").rstrip("\n") != upstream[file]:
                raise SystemExit("Vendored file differs from OpenAI: " + file)
        roots[module] = base
        graph[module] = [name.replace(".", "/") for name in IMPORTS.findall(source)]
        pending.extend(graph[module])
    digest = sha256()
    for file, source in sorted(upstream.items()):
        digest.update(f"{file}\0{source}\0".encode("utf-8"))
    print(f"{len(graph)} modules, including {len(upstream)} OpenAI sources.", flush=True)
    print("OpenAI source SHA-256", digest.hexdigest(), flush=True)
    if digest.hexdigest() != DIGEST[target]:
        raise SystemExit(f"Unexpected OpenAI source set or contents. Use revision {PIN}.")
    return graph, roots


def audit(module, msg):
    flat = " ".join(msg.split())
    for name in AUDIT.get(module, ()):
        report = (f"'CatalanProof.{name}' depends on axioms: "
                  "[propext, Classical.choice, Quot.sound]")
        if report not in flat:
            raise SystemExit("Missing or unexpected axiom report for " + name)
    if module == FULL:
        expected = "CatalanProof.transcendental_catalan : Transcendental ℚ OAI.InternalCatalan.catalan"
        if expected not in flat:
            raise SystemExit("Missing closed theorem signature")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("openai_lean", type=Path, help="lean/ directory at the pinned OpenAI revision")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="Lake packages directory containing prebuilt mathlib")
    parser.add_argument("--snapshot", action="store_true", help="use a source snapshot without Git metadata")
    parser.add_argument("--prebuilt", type=Path, help="reuse OpenAI .olean files under this directory")
    parser.add_argument("--geometry-only", action="store_true", help="stop before the seven upstream proofs")
    parser.add_argument("--lean", default="lean", help="Lean executable or elan proxy")
    parser.add_argument("--jobs", type=int, default=2, help="maximum concurrent Lean processes")
    parser.add_argument("--dry-run", action="store_true", help="check inputs and build graph only")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if os.path.dirname(args.lean):
        args.lean = str(Path(args.lean).resolve(strict=True))
    lib = args.openai_lean.resolve(strict=True)
    if not args.snapshot and revision(lib) != PIN:
        raise SystemExit("Expected OpenAI revision " + PIN)
    packages = args.packages.resolve(strict=True)
    mathlib = packages / "mathlib"
    if (mathlib / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise SystemExit("Wrong mathlib toolchain")
    if (mathlib / ".git").exists() and revision(mathlib) != MATHLIB:
        raise SystemExit("Expected mathlib revision " + MATHLIB)
    if not (mathlib / ".lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Build or cache mathlib first")
    target = GEOMETRY if args.geometry_only else FULL
    graph, roots = sources(lib, target, args.snapshot)
    extra = []
    if args.prebuilt:
        cache = args.prebuilt.resolve(strict=True)
        for module in list(graph):
            if module.startswith("OAI/"):
                if not (cache / (module + ".olean")).is_file():
                    raise SystemExit("Missing prebuilt module " + module)
                del graph[module]
        graph = {k: [d for d in deps if d in graph] for k, deps in graph.items()}
        extra.append(str(cache))
        print("Reusing prebuilt OpenAI modules. Omit --prebuilt for a clean source build.", flush=True)
    order = TopologicalSorter(graph)
    order.prepare()
    checks = ROOT / ".checks"
    checks.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=checks) as tmp:
        paths = [tmp] + extra + sorted(str(d) for d in packages.glob("*/.lake/build/lib/lean") if d.is_dir())
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), ELAN_TOOLCHAIN=TOOLCHAIN)
        version = subprocess.check_output([args.lean, "--version"], cwd=ROOT, env=env, text=True)
        if "version 4.34.1," not in version:
            raise SystemExit("Expected Lean 4.34.1")
        print(version.strip(), flush=True)
        if args.dry_run:
            return

        def compile_module(module):
            out = Path(tmp) / (module + ".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            return subprocess.run([args.lean, "-j2", "-s65536", "-o", str(out), module + ".lean"],
                                  cwd=roots[module], env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")

        running = {}
        with ThreadPoolExecutor(args.jobs) as pool:
            while order.is_active():
                for module in order.get_ready():
                    running[pool.submit(compile_module, module)] = module
                for task in wait(running, return_when=FIRST_COMPLETED).done:
                    module = running.pop(task)
                    result = task.result()
                    msg = result.stdout
                    print(module, flush=True)
                    if msg:
                        print(msg, end="", flush=True)
                    if result.returncode or "sorryAx" in msg or "declaration uses 'sorry'" in msg:
                        for job in running:
                            job.cancel()
                        raise SystemExit("Lean check failed: " + module)
                    audit(module, msg)
                    order.done(module)
    if target == GEOMETRY:
        print("PASS: geometric comparison. The theorem still has seven upstream inputs.")
    else:
        print("PASS: closed Catalan transcendence theorem and explicit series.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
