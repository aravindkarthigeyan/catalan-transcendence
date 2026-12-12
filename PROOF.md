# Proof guide

[Project home](README.md) · [Geometric comparison](PATH_CONSTRUCTION.md) · [Build guide](UPSTREAM.md)

## The statement

The constant is the real series used in [OpenAI's family 005](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/005.md). The argument below uses the series definition and is independent of that project's irrationality proof.

$$
G=\sum_{n=0}^{\infty}\frac{(-1)^n}{(2n+1)^2}.
$$

The proof factors through a conditional reduction in [Iterated.lean](Catalan/Iterated.lean).

```lean
theorem transcendental_of_path_comparison
    (d : LoopD.DQual) [Drive.Closure]
    (Gm : LogVertex principalLog) (F : PathComparison) :
    Transcendental ℚ (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2)
```

Here is where the four inputs come from.

| Input | Role | Construction |
| --- | --- | --- |
| `LoopD.DQual` | Transfer polynomial relations to right translates of a ready comparison matrix | [HoffmanBasis.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean) |
| `Drive.Closure` | Preserve readiness under direct sums and reindexing | [ZetaAndExponentials.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean) |
| `LogVertex principalLog` | Supply the logarithm matrix and its finite Kummer actions | [Frames.lean](upstream/Frames.lean), theorem `logVertex_exists` |
| `PathComparison` | Supply the length-two word matrix with the three specified reference integrals | [CatalanCurve.lean](upstream/CatalanCurve.lean), theorem `pathComparison_exists` |

The [geometric comparison](PATH_CONSTRUCTION.md) uses five upstream curve results. Four are assembled in [CurvePeriodFoundations.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean), and the fifth is `CoverReadyQual.assembled` in the zeta and exponentials module. Together with transfer and closure these give the seven proof terms applied in [WithOpenAI.lean](upstream/WithOpenAI.lean). The argument needs no additional general monodromy conjecture from the preprint.

## The integral identity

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
3. [Comparison.lean](Catalan/Comparison.lean) transfers the rational relations expressing the first three word rows in terms of $1$ and $\tau$. These rows stay fixed. The change in the reference column is therefore supported in length two. Its contribution to $W$ is $\tau^2e(m)$ for some dyadic integer $m$, since the leading length-two entries are integral multiples of $\tau^2$. Those same leading entries remain fixed at every power of the action. No computation of the length-two Galois cocycle is required.
4. The corrected coordinate $2W-\tau L$ moves by $\tau^2 e(2m-u)$ at each step. The quantity $2m-u$ is a dyadic unit, so this increment is nonzero. A nonzero rational polynomial vanishing at the corrected coordinate would vanish on an infinite arithmetic progression. [Orbit.lean](Catalan/Orbit.lean) checks the polynomial substitution and finite-root contradiction.
