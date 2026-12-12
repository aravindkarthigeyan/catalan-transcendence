# Toward the transcendence of Catalan’s constant

[Build](#build) · [Check the theorem](#check-the-theorem) · [Proof guide](PROOF.md) · [Open problem](PATH_CONSTRUCTION.md) · [Verification log](verification.txt)

Catalan’s constant is the alternating sum over the odd squares

$$
G = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n+1)^2}.
$$

This Lean 4 project relates $G$ to an iterated integral along a path from $-i$ to $i$. It then shows how a parity argument over the 2-adic integers would force $G$ to be transcendental.

> [!IMPORTANT]
> **The transcendence result is conditional.** Lean proves the integral identity unconditionally. The missing step is to realize the integrals as entries of a geometric comparison matrix with the required properties. The [proof guide](PROOF.md) lists all four inputs to the reduction and their status.

## Build

Install Git and [Elan](https://lean-lang.org/install/), the Lean toolchain manager. Open a terminal and run the following commands. Elan uses the version in [lean-toolchain](lean-toolchain). The first build needs internet access to download Lean and Mathlib.

```sh
git clone https://github.com/aravindkarthigeyan/catalan-transcendence.git
cd catalan-transcendence
lake exe cache get
lake build Catalan
```

The build uses **Lean 4.34.1** and [pinned dependencies](lake-manifest.json). The Mathlib cache saves a lengthy source build. The standalone target includes the OpenAI interfaces it needs, so you can build it without the full OpenAI repository.

## Check the theorem

Run this from the repository root, even if Lake says the build is already up to date.

```sh
lake env lean Catalan.lean
```

[The entry point](Catalan.lean) prints the theorem types and the axioms they use. Look for these two declarations in the output.

| Declaration | What Lean checks |
| --- | --- |
| [`catalan_integral_identity`](Catalan/Iterated.lean) | An exact identity for $G$ with no mathematical hypotheses |
| [`transcendental_of_path_comparison`](Catalan/Iterated.lean) | Transcendence over $\mathbb{Q}$ given the transfer theorem, closure under direct sums and reindexing, and two geometric inputs |

The second declaration makes the assumptions visible.

```lean
theorem transcendental_of_path_comparison (d : LoopD.DQual) [Drive.Closure]
    (Gm : LogVertex principalLog) (F : PathComparison) :
    Transcendental ℚ (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2)
```

The [recorded verification](verification.txt) reports only `propext`, `Classical.choice` and `Quot.sound` for both declarations. The four parameters above are still required. Lean’s `#print axioms` reports axioms used by a proof, while `#check` shows the hypotheses in its type.

### Recheck the standalone modules

With Python 3 and the dependencies from the build above, run

```sh
python -B verify.py .lake/packages --output .checks/replay
```

On systems where Python 3 is named `python3`, use that command instead. The verifier recompiles all 37 standalone modules in dependency order, prints their SHA-256 hashes, and checks the selected declarations and axiom reports. A successful run ends with `PASS: conditional targets.` followed by the scope of the check.

For an offline run, use a local copy of the pinned toolchain and replace `.lake/packages` with the directory containing a prebuilt Mathlib and its Lake dependencies. The [recorded run](verification.txt) used that route. To select a specific Lean executable, pass `--lean /path/to/lean`.

## The key calculation

Let $\tau=2\pi i$ and $L=\log(1+i)$ on the principal branch. Follow $z(r)=(1-r^2)/2+ir$ for $-1\leq r\leq1$. Integrate $dz/(1-z)$ first and $dz/z$ second along this path, and call the resulting iterated integral $W$. Lean proves

$$
\boxed{2W-\tau L=4iG}.
$$

The reduction uses a shift of this corrected coordinate by $\tau^2 e(2m-u)$, where $e$ embeds the 2-adic integers into $\mathbb{C}$. The crucial observation is that $u$ is odd. Whatever the unknown 2-adic integer $m$ is, the shift cannot vanish. Under the comparison hypotheses, any polynomial relation for $4iG$ would then hold at infinitely many distinct points.

## Explore the formalization

| Topic | Files |
| --- | --- |
| Series and dilogarithm | [Series](Catalan/Series.lean), [Derivative](Catalan/Derivative.lean), [Boundary](Catalan/Boundary.lean) |
| Path and iterated integrals | [Arc](Catalan/Arc.lean), [Holonomy](Catalan/Holonomy.lean), [Iterated](Catalan/Iterated.lean) |
| Sign change and parity | [Sign](Catalan/Sign.lean), [Kummer](Catalan/Kummer.lean), [Dyadic](Catalan/Dyadic.lean) |
| Comparison and polynomial contradiction | [Comparison](Catalan/Comparison.lean), [Orbit](Catalan/Orbit.lean), [Assembly](Catalan/Assembly.lean) |

To work on the missing step, start with the definition of [`PathComparison`](Catalan/Iterated.lean) and the [geometric construction plan](PATH_CONSTRUCTION.md). The [full OpenAI integration](upstream/WithOpenAI.lean) is an **unchecked draft** outside the default build. See [the optional build instructions](UPSTREAM.md).

## Troubleshooting

- **Wrong Lean version** — Run `lean --version` from the repository root. Check that Elan is on your PATH and the version matches [lean-toolchain](lean-toolchain).
- **Missing Mathlib files** — Run `lake exe cache get` from the root, then retry `lake build Catalan`.
- **Unknown module when checking a file** — Build the project first and use `lake env lean` so Lean can find compiled dependencies.

## Sources

The 16 files under [OAI](OAI/) come from [openai/math at `0a7d702`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI) under the [Apache 2.0 license](OAI/LICENSE). They include OpenAI’s definition of Catalan’s constant and the transfer interface. The [upstream irrationality result](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/005.md) is a separate result and is not needed in this reduction.
