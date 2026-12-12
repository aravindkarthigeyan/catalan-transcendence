import Catalan
import upstream.Orientation
import OAI.NumberTheory.Transcendence.Curves.GM.Basis

/-! # A normalized comparison basis for the two signed pole forms

The second form on the line punctured at 0 and 1 is dt/(1−t).
Reverse its dual loop so the two sign changes cancel on the diagonal.
Then prescribe the reference path without changing the source loops.
-/

noncomputable section

open OAI.NumberTheory.Transcendence
open Curves KaehlerDifferential

namespace CatalanProof

section

variable {X : Type} [TopologicalSpace X] (b : PathBasis X Bool) (x : X)

private def flipGen : PathBasis X Bool where
  equiv := b.equiv.trans loopEquiv.toEquiv
  equiv_trans p q := by
    change loopEquiv (b.equiv (p.trans q)) = loopEquiv (b.equiv q) * loopEquiv (b.equiv p)
    rw [b.equiv_trans, map_mul]

private theorem flipGen_zero : (flipGen b).gen x false = b.gen x false := by
  apply (flipGen b).equiv.injective
  rw [PathBasis.equiv_gen]
  change FreeGroup.of false = loopEquiv (b.equiv (b.gen x false))
  rw [b.equiv_gen, loopEquiv_false]

private theorem flipGen_one : (flipGen b).gen x true = (b.gen x true).symm := by
  apply (flipGen b).equiv.injective
  rw [PathBasis.equiv_gen]
  change FreeGroup.of true = loopEquiv (b.equiv (b.gen x true).symm)
  rw [b.equiv_symm, b.equiv_gen, map_inv, loopEquiv_true, inv_inv]

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {ι : k →+* ℂ}
  [IsAnalyticCurve (Sol ι A)] {x : Sol ι A}

private theorem single_neg (γ : πpath x x) (ω : Ω[A⁄k]) :
    regularWord γ [-ω] = -regularWord γ [ω] := by
  simpa only [regularWord.slot_apply, List.nil_append] using
    map_neg (regularWord.slot γ [] []) ω

private theorem single_rev (γ : πpath x x) (ω : Ω[A⁄k]) :
    regularWord γ.symm [ω] = -regularWord γ [ω] := by
  rw [eq_neg_iff_add_eq_zero, ← regularWord.single_trans]
  simp [regularWord]

end

variable (p : Bool ↪ gaussian)

/-- Choose dlog at the first pole and negative dlog at the second. -/
def signedForms (i : Bool) : Ω[(poleLine p).R⁄gaussian] :=
  if i then -poleDlog p i else poleDlog p i

variable [CurveTopo] [FreeLine]

theorem signed_basis [Perfect] : IsFormBasis (signedForms p) := by
  refine IsFormBasis.of_basis (flipSecondBasis (poleDlog_basis p (algebraMap gaussian ℂ)).basis) ?_
  intro i
  cases i <;> simp [signedForms]

attribute [local instance] analyticCurve

/-- A prescribed path between distinct points can serve as the reference
path while the signed forms retain first-period matrix 2πi times the identity. -/
theorem signed_normal {x y : Sol (algebraMap gaussian ℂ) (poleLine p).R}
    (hne : x ≠ y) (γ : πpath x y) :
    ∃ b : PathBasis (Sol (algebraMap gaussian ℂ) (poleLine p).R) Bool,
      b.refPath x y = γ ∧ b.firstPeriod (signedForms p) x = Matrix.of normalized := by
  obtain ⟨b, hb⟩ := poleLine_normal p (algebraMap gaussian ℂ)
  obtain ⟨c, hc, hγ⟩ := (flipGen b).exists_adjusted hne γ
  refine ⟨c, hγ, ?_⟩
  have hreg (u v : Bool) : regularWord (b.gen x v) [poleDlog p u] =
      if u = v then tatePeriod else 0 := hb x u v
  apply Matrix.ext
  intro i j
  change regularWord (c.gen x j) [signedForms p i] = normalized i j
  rw [hc]
  cases i <;> cases j <;>
    simp [signedForms, flipGen_zero, flipGen_one, single_neg, single_rev, hreg, normalized, tau,
      tatePeriod]

#print axioms signed_basis
#print axioms signed_normal

end CatalanProof
