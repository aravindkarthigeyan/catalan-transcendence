import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Simultaneous reversal of the second loop and its dual form -/
noncomputable section
namespace CatalanProof

def invertSecond : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift (fun j => if j then (FreeGroup.of j)⁻¹ else FreeGroup.of j)

theorem invertSecond_involutive : Function.Involutive invertSecond := by
  have h : invertSecond.comp invertSecond = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    cases a <;> simp [invertSecond]
  exact fun x => DFunLike.congr_fun h x

def loopEquiv : FreeGroup Bool ≃* FreeGroup Bool where
  toFun := invertSecond
  invFun := invertSecond
  left_inv := invertSecond_involutive
  right_inv := invertSecond_involutive
  map_mul' := map_mul invertSecond

@[simp] theorem loopEquiv_false : loopEquiv (FreeGroup.of false) = FreeGroup.of false := by
  change invertSecond (FreeGroup.of false) = FreeGroup.of false
  simp [invertSecond]

@[simp] theorem loopEquiv_true : loopEquiv (FreeGroup.of true) = (FreeGroup.of true)⁻¹ := by
  change invertSecond (FreeGroup.of true) = (FreeGroup.of true)⁻¹
  simp [invertSecond]

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]

def flipSecondBasis (b : Module.Basis Bool k E) : Module.Basis Bool k E :=
  b.unitsSMul (fun j => if j then -1 else 1)

@[simp] theorem flipSecondBasis_apply (b : Module.Basis Bool k E) (j : Bool) :
    flipSecondBasis b j = if j then -b j else b j := by
  cases j <;> simp [flipSecondBasis, Module.Basis.unitsSMul_apply, Units.smul_def]

#print axioms loopEquiv_true
#print axioms flipSecondBasis_apply
end CatalanProof
