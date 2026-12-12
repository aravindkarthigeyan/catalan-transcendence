import Catalan
import OAI.NumberTheory.Transcendence.Curves.GM.Galois

/-!
# From upstream curve frames to the two Catalan vertices

The logarithm frame comes from the multiplicative group. For the other frame,
only the loop normalization and three specified iterated integrals are needed.
The class parameters here are the upstream assembly interfaces.
-/

noncomputable section
open OAI.NumberTheory.Transcendence Matrix Drive Curves
namespace CatalanProof

/-- Identify the seven coordinates of the word block with the actual length ≤ 2 words. -/
def pathWords : Letter ≃ Word Bool 2 :=
  toWords.trans {
    toFun := fun x => ⟨x.val, x.property⟩
    invFun := fun x => ⟨x.val, x.isLe⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

theorem pathWords_val (i : Letter) : (pathWords i).val = letters i := rfl

private theorem empty_column (M : Matrix (Word Bool 2) (Word Bool 2) ℂ) (i : Letter) :
    (M *ᵥ (1 : TWords ℂ Bool 2).coeff) (pathWords i) =
      M (pathWords i) (pathWords .nil) := by
  rw [Matrix.mulVec, dotProduct, ← pathWords.sum_comp, Finset.sum_eq_single Letter.nil]
  · simp [pathWords_val, letters]
  · intro j _ hj
    cases j <;> simp [pathWords_val, letters] at *
  · simp

variable [CurveTopo] [Perfect]

/-- The Betti vector of the reference path is supported at the empty word. -/
private theorem reference_column {L : Line gaussian} (C : Cover L)
    (F : PathFrame gaussian C Bool) (i : Letter) :
    (F.vertex 2).P.val (pathWords i) (pathWords .nil) =
      regularWord (F.b.refPath F.xc F.yc) ((letters i).map F.ω) := by
  have t := congrFun (F.b.compGL_betti F.basis 2 (F.b.refPath F.xc F.yc)) (pathWords i)
  rw [F.b.betti_refPath, empty_column, regularHolonomy_coeff, pathWords_val] at t
  exact t

variable [ProGalois] [CoverReady False]

/-- Specialize the multiplicative-group path to 1 + i, transporting both
the complex and the finite-level Galois matrices to the chosen coordinates. -/
theorem logVertex_exists [FreeLine] [Drive.Closure] : Nonempty (LogVertex principalLog) := by
  obtain ⟨F, -, -, -, hp, hg⟩ := GM.exists_frame principalLog ()
    (fun h => False.elim (principalLog_nontrivial h))
  have hr : (F.vertex 1).Ready False :=
    CoverReady.ready gaussian_dense (Cover.unit (GM.line gaussian)) F 1
  have hc : Continuous (F.vertex 1).gal := F.b.continuous_gal 1 F.x F.y
  refine ⟨⟨(F.vertex 1).reindex GM.wordEquiv.symm, hr.reindex _,
    Vertex.continuous_gal_reindex hc _, ?_, ?_, ?_⟩⟩
  · change (F.vertex 1).P.val GM.letter GM.letter = tau
    rw [hp, GM.matrix_apply]
    simp [tatePeriod, tau]
  · change (F.vertex 1).P.val GM.letter GM.empty = _
    rw [hp, GM.matrix_apply]
    simp
  · intro n hn g
    rw [Vertex.reindex_galMod, Groups.glReindex_val]
    have h : ((F.vertex 1).galMod n g).val = _ := hg n g
    rw [h]
    ext i j
    simp

/-- A normalized curve frame with the three stated integrals supplies the
second vertex. The triangular and leading coefficients follow from comparison. -/
theorem comparison_of_curve {L : Line gaussian} (C : Cover L)
    (F : PathFrame gaussian C Bool)
    (normal : F.b.firstPeriod F.ω F.xc = Matrix.of normalized)
    (ha : regularWord (F.b.refPath F.xc F.yc) [F.ω true] = firstIntegral 1)
    (hb : regularWord (F.b.refPath F.xc F.yc) [F.ω false] = secondIntegral 1)
    (hw : regularWord (F.b.refPath F.xc F.yc) [F.ω false, F.ω true] = wordIntegral 1) :
    Nonempty PathComparison := by
  refine ⟨{
    ι := Word Bool 2
    V := F.vertex 2
    e := pathWords
    ready := CoverReady.ready gaussian_dense C F 2
    cont := F.b.continuous_gal 2 F.x F.y
    tri := ?_
    lead := ?_
    ha := (reference_column C F .alpha).trans ha
    hb := (reference_column C F .beta).trans hb
    hw := (reference_column C F (.pair false true)).trans hw
  }⟩
  · intro i j h
    exact F.b.compGL_triangular F.basis 2 F.xc F.yc (pathWords i) (pathWords j) h
  · intro i j h
    have ht := F.b.compGL_leading F.basis 2 F.xc F.yc (pathWords i) (pathWords j) h
    rw [normal] at ht
    exact ht

#print axioms logVertex_exists
#print axioms comparison_of_curve
end CatalanProof
