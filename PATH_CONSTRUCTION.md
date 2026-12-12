# The geometric comparison

[Proof guide](PROOF.md) · [Verification instructions](UPSTREAM.md) · [Lean construction](upstream/CatalanCurve.lean)

The theorem `pathComparison_exists` constructs the object requested by [PathComparison](Catalan/Iterated.lean). Its five general inputs are `CurveTopo`, `Perfect`, `FreeLine`, `ProGalois` and `CoverReady False`. The logarithm block uses a subset of these inputs. The argument below records how the analytic integrals become entries of the comparison matrix.

## 1. Choose the path and field

Work over $K=\mathbb Q(i)$ inside $\mathbb C$. [Gaussian.lean](Catalan/Gaussian.lean) proves the field is dense and that the automorphisms fixing all roots of unity fix it pointwise. Use the identity cover of the affine line punctured at $0$ and $1$.

[ArcPath.lean](upstream/ArcPath.lean) defines the actual path by

$$
z(r)=\frac{1-r^2}{2}+ir,\qquad r=2t-1,\quad 0\le t\le1.
$$

It avoids both punctures, since $|z(r)|=(1+r^2)/2$ and $1-z(r)$ lies in the principal slit plane. The two endpoints $-i$ and $i$ are distinct and rational over $K$. In [CatalanCurve.lean](upstream/CatalanCurve.lean), `exists_polePt` supplies the algebraic points and `PathBasis.viaHomeo` lifts the path class through `poleEquiv`. Both endpoints are ordinary points of the open curve.

## 2. Fix the sign and the reference path

Index the forms by Booleans. Write

$$
\omega_{\mathrm{false}}=\beta=\frac{dz}{z},
\qquad
\omega_{\mathrm{true}}=\alpha=\frac{dz}{1-z}.
$$

The upstream pole form at $1$ is $dz/(z-1)$. Negating that form and reversing its dual loop contribute two minus signs. [Orientation.lean](upstream/Orientation.lean) proves the free-group automorphism and basis change. [Basis.lean](upstream/Basis.lean) applies them to the path basis, checks all four entries of the first-period matrix and obtains $\tau I_2$, where $\tau=2\pi i$. The lemma `exists_adjusted` makes our path the reference path while preserving both generators at the source.

## 3. Identify the analytic integrals

The upstream word convention puts the last differential first. The word $[\beta,\alpha]$ integrates $\alpha$ first. To compute its coefficient, [ArcPath.lean](upstream/ArcPath.lean) takes initial segments ending at $t=(r+1)/2$. The upstream [piecewise path lemmas](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/Integrals/Piecewise.lean) give continuity up to both endpoints. The three nonempty words vanish on the initial constant segment.

On the interior, a local complex coordinate agrees with the identity near each path point. Differentiating the initial-segment integrals in the original variable $r$ gives

$$
A'=\frac{z'}{1-z},\qquad B'=\frac{z'}{z},\qquad W'=A\frac{z'}{z}.
$$

These are precisely the conditions of [ArcHolonomy](Catalan/Holonomy.lean). The explicit interval integrals satisfy the same equations with the same initial values. Uniqueness of primitives and endpoint continuity yield `ArcPath.integrals`. This theorem has no mathematical hypotheses.

Finally, `oneForm_poleDlog` identifies the algebraic forms with pullbacks of the analytic forms. Functoriality of iterated integrals gives `lifted_path`, which proves all three identities on one algebraic path class.

## 4. Read the two comparison matrices

[Frames.lean](upstream/Frames.lean) identifies the seven indices with the empty word, two single letters and four length-two words. The Betti series of the reference path is $1$. The comparison formula therefore places the three integrals in the empty-word column. Triangularity and the leading-block formula give the remaining matrix conditions, with $\tau^2 I_4$ on the length-two diagonal block. The upstream readiness and Galois continuity results supply the arithmetic structure.

The same file constructs the second vertex using `GM.exists_frame` for $1+i$ with $L=\log(1+i)$. It reindexes the frame to put the loop before the reference path, yielding

$$
P_{\log}=\begin{pmatrix}\tau&L\\0&1\end{pmatrix}.
$$

It also checks the finite Kummer matrices. [Blocks.lean](Catalan/Blocks.lean) combines both vertices. The result `transcendental_catalan_of_openai` takes seven general upstream inputs, including `Drive.Closure` and `LoopD.DQual`. It takes no curve, basis, matrix or integral identities as parameters.
