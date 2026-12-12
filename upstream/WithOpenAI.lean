import Catalan
import upstream.Orientation
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Curves.GM.Galois
import OAI.NumberTheory.Transcendence.Curves.Integrals.Systems

/-!
Optional integration draft for the full OpenAI Lean build at revision
0a7d702ba75db81ba09de7600adeefcd637588c1. This file was not compiled
in the stand-alone build. Its statements remain conditional.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
namespace CatalanProof

theorem transcendental_with_openai (h : HasComparisonData) :
    Transcendental ℚ OAI.InternalCatalan.catalan :=
  transcendental_of_comparison LoopD.DQual.assembled h

open Matrix Drive Curves

local instance : Drive.Closure := Drive.Closure.assembled
local instance : CurveTopo := CurveTopo.assembled
local instance : Perfect := Perfect.assembled
local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled
local instance : CoverReady False := CoverReadyQual.assembled

/-- Specialize the upstream multiplicative-group path and reindex to Fin 2. -/
theorem gm_available : Nonempty (LogVertex principalLog) := by
  obtain ⟨F, -, -, -, hp, hg⟩ := GM.exists_frame principalLog ()
    (fun h => False.elim (principalLog_nontrivial h))
  have hr : (F.vertex 1).Ready False :=
    CoverReady.ready gaussian_dense (Cover.unit (GM.line gaussian)) F 1
  refine ⟨⟨(F.vertex 1).reindex GM.wordEquiv.symm, hr.reindex _,
    Vertex.continuous_gal_reindex (F.continuous_gal 1) _, ?_, ?_, ?_⟩⟩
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

theorem transcendental_with_path (F : PathComparison) :
    Transcendental ℚ OAI.InternalCatalan.catalan := by
  obtain ⟨G⟩ := gm_available
  exact transcendental_of_path_comparison LoopD.DQual.assembled G F

#check transcendental_with_path
#print axioms transcendental_with_path
open Matrix Curves

/-- Reverse the second loop while preserving the chosen reference path. -/
def reverseSecond {X : Type} [TopologicalSpace X] (b : PathBasis X Bool) :
    PathBasis X Bool where
  equiv := b.equiv.trans loopEquiv.toEquiv
  equiv_trans p q := by
    change loopEquiv (b.equiv (p.trans q)) = loopEquiv (b.equiv q) * loopEquiv (b.equiv p)
    rw [b.equiv_trans, map_mul]

section
variable {X : Type} [TopologicalSpace X] (b : PathBasis X Bool) (x y : X)

theorem reverseSecond_ref : (reverseSecond b).refPath x y = b.refPath x y := by
  apply (reverseSecond b).equiv.injective
  rw [PathBasis.equiv_refPath]
  change 1 = loopEquiv (b.equiv (b.refPath x y))
  rw [b.equiv_refPath, map_one]

theorem reverseSecond_zero : (reverseSecond b).gen x false = b.gen x false := by
  apply (reverseSecond b).equiv.injective
  rw [PathBasis.equiv_gen]
  change FreeGroup.of false = loopEquiv (b.equiv (b.gen x false))
  rw [b.equiv_gen, loopEquiv_false]

theorem reverseSecond_one : (reverseSecond b).gen x true = (b.gen x true).symm := by
  apply (reverseSecond b).equiv.injective
  rw [PathBasis.equiv_gen]
  change FreeGroup.of true = loopEquiv (b.equiv (b.gen x true).symm)
  rw [b.equiv_symm, b.equiv_gen, map_inv, loopEquiv_true, inv_inv]
end

/-- Convert our seven indices to the upstream truncated-word type. -/
def pathWords : Letter ≃ Word Bool 2 :=
  toWords.trans {
    toFun := fun x => ⟨x.val, x.property⟩
    invFun := fun x => ⟨x.val, x.isLe⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

theorem pathWords_val (i : Letter) : (pathWords i).val = letters i := rfl

variable {L : Line gaussian} (C : Cover L) (F : PathFrame gaussian C Bool)

private theorem reference_column (i : Letter) :
    (F.vertex 2).P.val (pathWords i) (pathWords .nil) =
      regularWord (F.b.refPath F.xc F.yc) ((letters i).map F.ω) := by
  have t := congrFun (F.b.compGL_betti F.basis 2 (F.b.refPath F.xc F.yc)) (pathWords i)
  rw [regularHolonomy_coeff, pathWords_val, F.b.betti_refPath, Matrix.mulVec, dotProduct,
    ← pathWords.sum_comp, Finset.sum_eq_single Letter.nil] at t
  · simpa [Series.coeff_eq, pathWords_val, letters, PathFrame.vertex_P] using t
  · intro j _ hj
    cases j <;> simp [Series.coeff_eq, pathWords_val, letters] at *
  · simp

/-- Remaining input in terms of regular word integrals on an actual curve.
The normalized first-period matrix records the orientations of the loops. -/
theorem transcendental_of_curve
    (normal : F.b.firstPeriod F.ω F.xc = Matrix.of normalized)
    (ha : regularWord (F.b.refPath F.xc F.yc) [F.ω true] = firstIntegral 1)
    (hb : regularWord (F.b.refPath F.xc F.yc) [F.ω false] = secondIntegral 1)
    (hw : regularWord (F.b.refPath F.xc F.yc) [F.ω false, F.ω true] = wordIntegral 1) :
    Transcendental ℚ OAI.InternalCatalan.catalan := by
  apply transcendental_with_path
  refine { ι := Word Bool 2, V := F.vertex 2, e := pathWords
           ready := CoverReady.ready gaussian_dense C F 2
           cont := F.continuous_gal 2
           tri := ?_, lead := ?_
           ha := (reference_column C F .alpha).trans ha
           hb := (reference_column C F .beta).trans hb
           hw := (reference_column C F (.pair false true)).trans hw }
  · intro i j h
    exact F.b.compGL_triangular F.basis 2 F.xc F.yc (pathWords i) (pathWords j) h
  · intro i j h
    have ht := F.b.compGL_leading F.basis 2 F.xc F.yc (pathWords i) (pathWords j) h
    rw [normal] at ht
    exact ht

#check transcendental_of_curve
#print axioms transcendental_of_curve
end CatalanProof
