# Transcendence of Catalan’s constant in Lean 4

[Theorem](upstream/WithOpenAI.lean) · [Build](#build-the-full-proof) · [Proof guide](PROOF.md) · [Geometric comparison](PATH_CONSTRUCTION.md) · [Verification log](upstream/verification-full.txt)

Catalan’s constant is the real number

$$
G = \sum_{n=0}^{\infty}\frac{(-1)^n}{(2n+1)^2}.
$$

Lean checks that $G$ is transcendental over $\mathbb{Q}$. The final declaration has no parameters.

```lean
CatalanProof.transcendental_catalan : Transcendental ℚ OAI.InternalCatalan.catalan
```

[WithOpenAI.lean](upstream/WithOpenAI.lean) also proves `transcendental_odd_square_sum` with the series expanded. Both declarations report exactly `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`. Lean’s `leanchecker` also replayed the final module against its imports. Independent reproduction and mathematical review are welcome.

## Build the full proof

Install [Elan](https://lean-lang.org/install/), Git and Python 3.9 or later. Use a fresh parent directory for the two checkouts. The commands below run in a terminal. On systems where Python 3 is named `python3`, use that executable instead.

```sh
git clone https://github.com/aravindkarthigeyan/catalan-transcendence.git
cd catalan-transcendence
lake exe cache get
git clone --filter=blob:none --no-checkout https://github.com/openai/math.git ../openai-math
git -C ../openai-math sparse-checkout set lean/OAI/NumberTheory/Transcendence lean/OAI/NumberTheory/Catalan/Estimates
git -C ../openai-math checkout --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
python -B upstream/check_full.py ../openai-math/lean --jobs 2
```

The checker uses **Lean 4.34.1**, pinned Mathlib and 705 OpenAI source files. It compiles 732 modules in total. Allow time for this build. A successful run ends with

```text
PASS: closed Catalan transcendence theorem and explicit series.
```

See [the build guide](UPSTREAM.md) for offline use, a source integrity check, parallelism settings and a faster check with prebuilt dependencies.

## What each build checks

| Command | Endpoint | Assumptions at that endpoint |
| --- | --- | --- |
| `lake build Catalan` | [Standalone reduction](Catalan.lean) | Transfer, closure and two comparison objects |
| `python -B upstream/check_full.py ../openai-math/lean --geometry-only` | [Geometric construction](upstream/CatalanCurve.lean) | Seven general OpenAI results |
| `python -B upstream/check_full.py ../openai-math/lean` | [Full theorem](upstream/WithOpenAI.lean) | No theorem parameters |

The first target is useful for a quick build. Run `lake env lean Catalan.lean` to see its signatures or `python -B verify.py .lake/packages` to reproduce the [standalone verification](verification.txt). A clean axiom report alone does not show whether a theorem is conditional. Check its type as well.

## The key calculation

Let $\tau=2\pi i$ and $L=\log(1+i)$ on the principal branch. Follow $z(r)=(1-r^2)/2+ir$ for $-1\leq r\leq1$. Integrate $dz/(1-z)$ first and $dz/z$ second along this path, and call the resulting iterated integral $W$. Lean proves

$$
\boxed{2W-\tau L=4iG}.
$$

A Galois action shifts this corrected coordinate by $\tau^2 e(2m-u)$, where $e$ embeds the 2-adic integers into $\mathbb{C}$. The crucial observation is that $u$ is odd. Whatever the unknown 2-adic integer $m$ is, the shift cannot vanish. The geometric comparison and the OpenAI transfer theorem then imply that any polynomial relation for $4iG$ would hold at infinitely many distinct points. A nonzero polynomial has only finitely many roots.

[ArcPath.lean](upstream/ArcPath.lean) proves that the actual path integrals satisfy the same differential equations and initial conditions as the explicit integrals. [Basis.lean](upstream/Basis.lean) handles the orientation of the loop at $1$. [Frames.lean](upstream/Frames.lean) constructs the logarithm block and extracts the reference column. [CatalanCurve.lean](upstream/CatalanCurve.lean) fits these constructions together over $\mathbb{Q}(i)$.

## Sources

This project uses [OpenAI’s Lean sources at commit 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). The 16 files under [OAI](OAI/) are included under the [Apache 2.0 license](OAI/LICENSE). The proof uses the [family 005 series definition](OAI/NumberTheory/Catalan/Estimates/Contract.lean) and results assembled in [family 382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md). It does not assume the separate irrationality result or a conjectural period bound.
