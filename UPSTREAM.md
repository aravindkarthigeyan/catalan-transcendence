# Build and audit the proof

The full check uses Lean 4.34.1, [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and [OpenAI at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). Use Git, Elan and Python 3.9 or newer. On systems where Python is named `python3`, substitute that executable.

## Clean build

From the root of this project, fetch the Mathlib cache and the pinned OpenAI sources. Choose a different checkout path if `../openai-math` already exists.

```sh
lake exe cache get
git clone --filter=blob:none --no-checkout https://github.com/openai/math.git ../openai-math
git -C ../openai-math sparse-checkout set lean/OAI/NumberTheory/Transcendence lean/OAI/NumberTheory/Catalan/Estimates
git -C ../openai-math checkout --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
python -B upstream/check_full.py ../openai-math/lean --jobs 2
```

The Python checker writes into a fresh directory under `.checks/`. It builds the dependency graph of [WithOpenAI.lean](upstream/WithOpenAI.lean), which comprises 705 upstream files and 27 project files. It runs the Lean compiler on each source with Mathlib and its dependencies on the search path. This can take a while. Reduce `--jobs` to 1 on a low-memory machine. Each Lean process gets two worker threads.

The checker verifies the toolchain, the OpenAI Git revision, the Mathlib revision when Git metadata is present, and the aggregate SHA-256 of the upstream source files. It compares the 16 vendored files against the corresponding checkout files. The source digest uses relative filenames, LF line endings and normalized final newlines. A nonzero compiler status, a detected `sorry`, a missing final signature or an unexpected axiom report fails the run.

## What the different checks cover

| Check | What it verifies |
| --- | --- |
| `lake build Catalan` | The standalone reduction and scalar integral calculation |
| `python -B verify.py .lake/packages` | Recompiles those 37 standalone modules and prints source hashes |
| `python -B upstream/check_full.py ../openai-math/lean --geometry-only` | Builds 164 modules through the geometric comparison and displays the seven general inputs |
| `python -B upstream/check_full.py ../openai-math/lean` | Builds all 732 modules through the named constant and the explicit real series |

Add `--dry-run` to the geometry or full check to verify the inputs and build graph without compiling. The source hash for the full target is `e1de274623519a72dac86b860ca4782546beb6a229708b4ff774e3e5d3875d7f`.

## Offline and incremental checks

Use `--packages /path/to/.lake/packages` for a prebuilt Mathlib dependency tree and `--lean /path/to/lean` for a local compiler. With these and the upstream checkout already present, the checker uses no network access.

For an unpacked source snapshot without Git metadata, pass `--snapshot`. The checker still verifies the source digest and uses the project's vendored OpenAI files if they are absent from the snapshot.

The optional `--prebuilt /path/to/openai-math/lean/.lake/build/lib/lean` flag reuses existing OpenAI object files and rebuilds the project files in isolation. This mode requires all upstream imports to be built already and trusts the supplied binaries. Omit this flag to recompile the OpenAI sources.

## Reading the result

In [CatalanCurve.lean](upstream/CatalanCurve.lean), `#check` shows the general OpenAI assumptions as parameters. In [WithOpenAI.lean](upstream/WithOpenAI.lean) all seven are provided by upstream proof terms. Inspect the type of `CatalanProof.transcendental_catalan` for any remaining parameters and inspect the axiom reports for both that declaration and `CatalanProof.transcendental_odd_square_sum`. The second declaration spells out the real series so readers can verify exactly which constant is covered.
