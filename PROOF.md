# Proof guide

[Project home](README.md) · [Remaining geometry](PATH_CONSTRUCTION.md)

## What the kernel checked

The constant is the real series used in [OpenAI's family 005](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/005.md). That project states **irrationality**. The reduction here does not use its irrationality proof.

$$
G=\sum_{n=0}^{\infty}\frac{(-1)^n}{(2n+1)^2}.
$$

The main entry point has the following type, with names opened as in the source.

```lean
theorem transcendental_of_path_comparison
    (d : LoopD.DQual) [Drive.Closure]
    (Gm : LogVertex principalLog) (F : PathComparison) :
    Transcendental ℚ (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2)
```

| Input | What it supplies | Status |
| --- | --- | --- |
| `LoopD.DQual` | Transfers polynomial relations to right translates of a ready comparison matrix | An assembled theorem occurs in [HoffmanBasis.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean). Only the interface and the rational-coefficient lemma are built here. |
| `Drive.Closure` | Preserves readiness under sums and changes of index | An assembled theorem occurs in [ZetaAndExponentials.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean). Its proof is outside this build. |
| `LogVertex principalLog` | A ready logarithm matrix with its finite Kummer actions | The adapter attempts to specialize [GM.exists_frame](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/GM/Galois.lean). This specialization is unverified. |
| `PathComparison` | A ready length-two word matrix with the three integrals in its reference column | **Unresolved.** The analytic values are proved. The identification with the upstream geometric object remains open in this project. |

The shorter theorem `transcendental_of_comparison` has two inputs, `LoopD.DQual` and `HasComparisonData`. It packages both paths into one matrix. The alternate theorem `transcendental_catalan_series` uses `HasCatalanFrame` and winding information. These are alternative reductions. None produces the missing matrix.

The checked declarations report only `propext`, `Classical.choice` and `Quot.sound`. Explicit arguments and typeclass arguments remain assumptions even with this axiom report. No part of the argument assumes the general monodromy assertion from the preprint. The [scope of family 382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) distinguishes that assertion from the published Lean comparator targets.

## The unconditional identity

Write $\tau=2\pi i$, $L=\log(1+i)$ on the principal branch and

$$
z(r)=\frac{1-r^2}{2}+ir,\qquad -1\le r\le 1.
$$

Define $A(s)=\int_{-1}^s z'(r)/(1-z(r))\,dr$, $B(s)=\int_{-1}^s z'(r)/z(r)\,dr$ and $W(s)=\int_{-1}^s A(r) z'(r)/z(r)\,dr$. The checked proofs establish

$$
A(1)=\tau/4,\qquad B(1)=\tau/2,\qquad
\boxed{2W(1)-\tau L=4iG}.
$$

The path remains inside the open unit disk except at the endpoints. It misses both poles. [Derivative.lean](Catalan/Derivative.lean) differentiates the dilogarithm series inside the disk. [Boundary.lean](Catalan/Boundary.lean) gives continuity at its boundary. [Holonomy.lean](Catalan/Holonomy.lean) uses uniqueness of primitives on the interior and continuity at both endpoints to evaluate the iterated integral. [Series.lean](Catalan/Series.lean) proves the identity $\operatorname{Li}_2(i)-\operatorname{Li}_2(-i)=2iG$ by absolute convergence and pairing. The result `catalan_integral_identity` has no mathematical hypotheses.

## Why the reduction works

1. [Sign.lean](Catalan/Sign.lean) constructs an automorphism of the complex field fixing every root of unity and negating the square roots of $1+i$. It takes a commutator of conjugation with an automorphism fixing $i$ and negating $\sqrt2$. For $a^2=1+i$, the product $a\bar a$ has square $2$. This forces the sign change. The automorphism is purely algebraic.
2. [Kummer.lean](Catalan/Kummer.lean) and [Blocks.lean](Catalan/Blocks.lean) turn the finite Kummer matrices into an odd dyadic displacement $u$ in the logarithm column. [Embedding.lean](Catalan/Embedding.lean) constructs an abstract embedding $e:\mathbb Z_2\to\mathbb C$.
3. [Comparison.lean](Catalan/Comparison.lean) transfers the rational relations expressing the first three word rows in terms of $1$ and $\tau$. They stay fixed. The change in the reference column is therefore supported in length two. Its contribution to $W$ is $\tau^2e(m)$ for some dyadic integer $m$, since the leading length-two entries are integral multiples of $\tau^2$. Those same leading entries remain fixed at every power of the action. No computation of the length-two Galois cocycle is required.
4. The corrected coordinate $2W-\tau L$ moves by $\tau^2 e(2m-u)$ at each step. The quantity $2m-u$ is a dyadic unit, so this increment is nonzero. A nonzero rational polynomial vanishing at the corrected coordinate would vanish on an infinite arithmetic progression. [Orbit.lean](Catalan/Orbit.lean) checks the polynomial substitution and finite-root contradiction.
