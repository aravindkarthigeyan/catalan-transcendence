# Constructing the missing comparison

This is a mathematical plan for the remaining Lean proof. The proposed use of the OpenAI curve library has **not** been checked locally. Every upstream reference below points at [the pinned revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence). The reduction and all scalar integral evaluations are checked independently.

## The concrete goal

In [Iterated.lean](Catalan/Iterated.lean), `PathComparison` asks for an actual `Drive.Vertex` over the Gaussian field, a proof of readiness, continuity of the integral Galois action, triangular and leading-block formulas, and three entries of the reference column. The unknown values of the Galois action on this vertex do not appear in the interface. They can remain unknown.

The shortest intended route is the last theorem of [WithOpenAI.lean](upstream/WithOpenAI.lean). It tries to derive the reduction from one `PathFrame` on a cover of a punctured line. Its remaining premises are a normalized first-period matrix and three identities of regular word integrals. Even if this draft compiles, these premises must still be supplied.

### 1. The field and the logarithm

Use $K=\mathbb Q(i)$ inside $\mathbb C$. [Gaussian.lean](Catalan/Gaussian.lean) proves it is a dense number field fixed by all automorphisms fixing roots of unity. The logarithm data for $1+i$ are explicit in [Assembly.lean](Catalan/Assembly.lean).

In [GM/Galois.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/GM/Galois.lean), `GM.exists_frame` gives a frame with comparison matrix and Galois matrices modulo every positive integer $n$. In the order loop, reference path, they should be

$$
P_{\log}=\begin{pmatrix}\tau & L\\ 0&1\end{pmatrix},
\qquad
g_{\log,n}=\begin{pmatrix}\chi_n & \kappa_n(1+i)\\0&1\end{pmatrix}.
$$

Here $L=\log(1+i)$ and $\tau=2\pi i$. The adapter reindexes by `GM.wordEquiv.symm`. Check the equations against [GM/Matrix.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/GM/Matrix.lean) and the ready identity cover `Cover.unit (GM.line gaussian)`. The assembled results are in [ZetaAndExponentials.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean) and [CurvePeriodFoundations.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean).

### 2. An ordinary path without a tangential endpoint

Take the line with punctures $p(\mathrm{false})=0$ and $p(\mathrm{true})=1$. Use its identity cover. The path

$$
z(r)=(1-r^2)/2+ir,\qquad -1\le r\le1,
$$

has distinct endpoints $-i$ and $i$, both in $K$. [Arc.lean](Catalan/Arc.lean) verifies the norm, derivative and branch conditions. For the upstream unit interval put $r=2t-1$. Map to the solution space by the inverse of `poleEquiv`. Obtain the two rational points with `exists_polePt` and identify the complex endpoints by injectivity of `poleEquiv`.

Use [Integrals/Line.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/Integrals/Line.lean) for `poleLine_normal`, `poleDlog_basis` and `oneForm_poleDlog`. Use [GM/Basis.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/GM/Basis.lean) for `PathBasis.exists_adjusted`, which assigns the chosen path as reference while keeping the generators at its source.

The desired differentials are
$$
\omega_{\mathrm{false}}=\beta=dz/z,\qquad
\omega_{\mathrm{true}}=\alpha=dz/(1-z).
$$

There is a sign to handle. The pole form at $1$ is $dz/(z-1)$. Negate that form **and** reverse the corresponding generator. The first-period matrix then remains $\tau I_2$. [Orientation.lean](upstream/Orientation.lean) checks the underlying free-group automorphism and basis change in Mathlib. Its [separate axiom report](upstream/orientation-check.txt) concerns only those algebraic lemmas. The specialization to the path basis is part of the unchecked adapter. To show the resulting first-period equality, use linearity of the one-letter period in the de Rham class and additivity in the loop. Inversion gives the second minus sign. Verify all four entries.

### 3. Identify the analytic solutions

The upstream convention lists the last differential first. Therefore the two-letter value is the entry for $[\mathrm{false},\mathrm{true}]$, with $\alpha$ integrated first. For each prefix of the reference path take the regular word integrals of $[\alpha]$, $[\beta]$, and $[\beta,\alpha]$. Express the prefix parameter as $t=(r+1)/2$. The goal is to prove `ArcHolonomy` for these three functions of $r$.

- [Integrals/Piecewise.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/Integrals/Piecewise.lean) supplies `branchAt_segmentTo` and `iteratedIntegral_continuousAt`. These address continuity up to both endpoints. The length-positive initial values vanish on the constant path.
- At interior points, use `iteratedIntegral_deriv_cons` together with `HasPathDerivAt.branch_real` in a local coordinate, or the lemma `regularWord_branch` for explicit form expressions. In the coordinate $z$ the scalar coefficients are $z'/(1-z)$ and $z'/z$. The derivative of the two-letter coefficient is the first coefficient times $z'/z$. Account for the factor of two in the unit-interval parameterization and its inverse when changing back to $r$.
- Apply [ArcHolonomy.endpoint](Catalan/Holonomy.lean). The concrete interval integrals satisfy the same system by `integral_system`. Thus both triples at the endpoint agree. This is precisely the identification required in the draft theorem `transcendental_of_curve`.

### 4. Finish the comparison

[Integrals/Comparison.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/Integrals/Comparison.lean) provides `compGL_betti`, `compGL_triangular` and `compGL_leading`. The reference path has Betti series $1$. The first identity reads its regular word integrals in the empty column. The leading formula is a product of one-letter periods, which yields diagonal $\tau^2$ on the length-two block with this normalization. The generic matrix algebra after these identifications is verified in [Words.lean](Catalan/Words.lean).

For the two vertices, [Integrals/Frame.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/Integrals/Frame.lean) gives the interface `CoverReady.ready`. [Integrals/Systems.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/Integrals/Systems.lean) gives `PathFrame.continuous_gal`. Apply the identity cover to each line. The verified direct-sum construction [Blocks.lean](Catalan/Blocks.lean) uses closure under sums and reindexing. The resulting `ComparisonData` feeds [Comparison.lean](Catalan/Comparison.lean).

## Completion criterion

A full proof needs a closed declaration of type `Transcendental ℚ OAI.InternalCatalan.catalan`, with **no** argument for a path, matrix, transfer theorem or typeclass still awaiting construction. Run `#check` and `#print axioms` on that declaration in the full build. The current project reaches the conditional reduction only.
