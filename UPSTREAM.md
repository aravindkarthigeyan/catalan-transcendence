# Optional OpenAI integration

**Status** — The full-library adapter is an unchecked draft. The [standalone build](README.md#build) does not require this setup.

The toolchain is Lean 4.34.1. The Mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`. The sixteen files under `OAI/` come from [openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI) and are included under [Apache 2.0](OAI/LICENSE). They include the Catalan definition, transfer interface, vertex operations and logarithm data.

The following commands describe the intended setup for checking [WithOpenAI.lean](upstream/WithOpenAI.lean). Its proof attempts may need adjustments. The first command runs in the `lean/` directory of a separate OpenAI checkout at revision `0a7d702ba75db81ba09de7600adeefcd637588c1` with its dependencies installed.

```sh
lake build OAI.NumberTheory.Catalan.Estimates.Contract OAI.NumberTheory.Transcendence.Curves.GM.Galois OAI.NumberTheory.Transcendence.Curves.Integrals.Systems OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
```

Then run the adapter check from this project's root.

```sh
python -B upstream/check_full.py /path/to/openai-math/lean
```

The second script checks the revision, compares the source files and builds the Catalan modules against the upstream binaries in a separate directory. It leaves the upstream source unchanged. Even a successful adapter check would still require the geometric input in [PATH_CONSTRUCTION.md](PATH_CONSTRUCTION.md) to close the theorem.
