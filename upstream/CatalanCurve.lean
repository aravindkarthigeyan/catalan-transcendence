import upstream.ArcPath
import upstream.Basis
import upstream.Frames

/-!
# The geometric comparison for Catalan's constant

The reference path is the lift of the explicit arc under the punctured-line
homeomorphism. Both endpoints are rational over ℚ(i). The hypotheses of the
final theorem are exactly the seven upstream inputs used in the OpenAI
Hoffman actor assembly. No Catalan-specific comparison data are arguments.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open Curves

namespace CatalanProof

private abbrev emb := algebraMap gaussian ℂ
private abbrev U := (poleLine punctures).R
private abbrev points := poleEquiv punctures emb

private theorem pullAlpha :
    oneForm emb (signedForms punctures true) =
      OneForm.pull points (hol_poleEquiv punctures emb) ArcPath.alpha := by
  simp only [signedForms, ite_true, map_neg, oneForm_poleDlog, ArcPath.alpha]
  ext f z hf
  rw [OneForm.neg_eval, OneForm.pull_eval _ _ _ hf, OneForm.pull_eval _ _ _ hf,
    OneForm.neg_eval]

private theorem pullBeta :
    oneForm emb (signedForms punctures false) =
      OneForm.pull points (hol_poleEquiv punctures emb) ArcPath.beta :=
  oneForm_poleDlog punctures false

variable [CurveTopo]
attribute [local instance] analyticCurve

/-- Lift the path between the two specified rational points. Transport all
three coefficients through the same homeomorphism, in the same order. -/
private theorem lifted_path {x y : Sol emb U}
    (hx : points x = arcPt (-1)) (hy : points y = arcPt 1) :
    ∃ γ : πpath x y,
      regularWord γ [signedForms punctures true] = firstIntegral 1 ∧
      regularWord γ [signedForms punctures false] = secondIntegral 1 ∧
      regularWord γ [signedForms punctures false, signedForms punctures true] =
        wordIntegral 1 := by
  obtain ⟨γ, e⟩ := (PathBasis.viaHomeo points x y).surjective
    ((Path.Homotopic.Quotient.mk arcPath).cast hx hy)
  have tr (l : List (OneForm (poleDomain complexPoles))) :
      iteratedIntegral γ (l.map (OneForm.pull points (hol_poleEquiv punctures emb))) =
        iteratedIntegral (.mk arcPath) l := by
    change γ.map (points : C(Sol emb U, poleDomain complexPoles)) = _ at e
    refine (iteratedIntegral_map γ (points : C(Sol emb U, poleDomain complexPoles))
      (hol_poleEquiv punctures emb) l).symm.trans ?_
    rw [e, iteratedIntegral_cast_fun]
  refine ⟨γ, ?_⟩
  simp only [regularWord, List.map_cons, List.map_nil, pullAlpha, pullBeta]
  exact ⟨(tr [ArcPath.alpha]).trans ArcPath.integrals.1,
    (tr [ArcPath.beta]).trans ArcPath.integrals.2.1,
    (tr [ArcPath.beta, ArcPath.alpha]).trans ArcPath.integrals.2.2⟩

variable [Perfect] [FreeLine] [ProGalois] [CoverReady False]

/-- Existence of the full seven-coordinate period block, with its arithmetic
structure, signed first periods and the required three reference integrals. -/
theorem pathComparison_exists : Nonempty PathComparison := by
  obtain ⟨x, hx⟩ := exists_polePt punctures (ι := emb) (z := arcPt (-1))
    ⟨⟨-Complex.I, gaussian.neg_mem gaussian_i⟩, arc_left.symm⟩
  obtain ⟨y, hy⟩ := exists_polePt punctures (ι := emb) (z := arcPt 1)
    ⟨⟨Complex.I, gaussian_i⟩, arc_right.symm⟩
  have hne : x.extend emb ≠ y.extend emb := by
    intro h
    have eq := hx.symm.trans ((congrArg points h).trans hy)
    have e : arc (-1) = arc 1 := congrArg Subtype.val eq
    have := congrArg Complex.im e
    norm_num [arc_im] at this
  obtain ⟨γ, ha, hb, hw⟩ := lifted_path (x := x.extend emb) (y := y.extend emb) hx hy
  obtain ⟨b, href, normal⟩ := signed_normal punctures hne γ
  subst γ
  let F : PathFrame gaussian (Cover.unit (poleLine punctures)) Bool :=
    ⟨x, y, b, signedForms punctures, signed_basis punctures⟩
  exact comparison_of_curve (Cover.unit (poleLine punctures)) F normal ha hb hw

/-- Conditional only on the upstream analytical and arithmetic inputs. -/
theorem transcendental_catalan_of_openai [Drive.Closure] (d : LoopD.DQual) :
    Transcendental ℚ OAI.InternalCatalan.catalan := by
  obtain ⟨G⟩ := logVertex_exists
  obtain ⟨F⟩ := pathComparison_exists
  exact transcendental_of_path_comparison d G F

#check pathComparison_exists
#print axioms pathComparison_exists
#check transcendental_catalan_of_openai
#print axioms transcendental_catalan_of_openai

end CatalanProof
