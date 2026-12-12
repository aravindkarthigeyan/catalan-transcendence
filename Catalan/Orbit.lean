import Catalan.Series
import OAI.NumberTheory.Catalan.Estimates.Contract
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The complex calculation and the polynomial obstruction -/

noncomputable section
namespace CatalanProof
open Complex

/-- Match the expression used in OpenAI's irrationality theorem. -/
theorem G_eq_oai : G = OAI.InternalCatalan.catalan := by
  unfold G OAI.InternalCatalan.catalan
  congr 1
  funext n
  push_cast
  rfl

def tau : ℂ := 2 * Real.pi * I
def logPoint : ℂ := Complex.log (1 + I)

/-- The analytic value to match with the length-two coordinate of the path
from −i to i in the right half-disk, with dt/(1−t) before dt/t. -/
def pathValue : ℂ := Li₂ I - Li₂ (-I) + (Real.pi * I) * logPoint

theorem tau_ne_zero : tau ≠ 0 := by
  unfold tau
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem path_correction :
    2 * pathValue - tau * logPoint = 4 * I * (G : ℂ) := by
  rw [pathValue, li2_I_sub_neg_I, tau]
  ring

theorem algebraic_correction (h : IsAlgebraic ℚ G) :
    IsAlgebraic ℚ (2 * pathValue - tau * logPoint) := by
  rw [path_correction]
  have hi : IsAlgebraic ℚ I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [I_sq]
    simpa using (isAlgebraic_algebraMap (A := ℂ) (-1 : ℚ))
  have hfour : IsAlgebraic ℚ (4 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (A := ℂ) (4 : ℚ))
  let f : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with
    commutes' := fun q => by simp }
  exact (hfour.mul hi).mul (h.algHom f)

/-- A nonzero polynomial has only finitely many roots in ℂ. -/
theorem translation_forces_transcendental (x step : ℂ) (hs : step ≠ 0)
    (h : ∀ p : Polynomial ℚ, Polynomial.aeval x p = 0 →
      ∀ n : ℕ, Polynomial.aeval (x + (n : ℂ) * step) p = 0) :
    Transcendental ℚ x := by
  rintro ⟨p, hp, hpx⟩
  let f (n : ℕ) := x + (n : ℂ) * step
  have hi : Function.Injective f := by
    intro a b hab
    have he : (a : ℂ) = b := mul_right_cancel₀ hs (add_left_cancel hab)
    exact_mod_cast he
  apply Set.infinite_range_of_injective hi
  apply (p.rootSet_finite ℂ).subset
  rintro _ ⟨n, rfl⟩
  exact (Polynomial.mem_rootSet_of_ne hp).mpr (h p hpx n)

def correctionPoly {ι : Type} (t l w : ι) : MvPolynomial ι ℚ :=
  2 * MvPolynomial.X w - MvPolynomial.X t * MvPolynomial.X l

theorem eval_correction {ι : Type} (t l w : ι) (x : ι → ℂ) (p : Polynomial ℚ) :
    MvPolynomial.aeval x (Polynomial.aeval (correctionPoly t l w) p) =
    Polynomial.aeval (2 * x w - x t * x l) p := by
  rw [← AlgHom.comp_apply, ← Polynomial.aeval_algHom]
  simp [correctionPoly]

/-- Only the indicated linear combination needs to move in an arithmetic progression. -/
theorem of_coordinate_orbit {ι : Type} (t l w : ι) (x : ι → ℂ) (orbit : ℕ → ι → ℂ)
    (ht : x t = tau) (hl : x l = logPoint) (hw : x w = pathValue)
    (transfer : ∀ f : MvPolynomial ι ℚ, MvPolynomial.aeval x f = 0 →
      ∀ n, MvPolynomial.aeval (orbit n) f = 0)
    (step : ℂ) (hne : step ≠ 0)
    (moves : ∀ n, 2 * orbit n w - orbit n t * orbit n l =
       2 * pathValue - tau * logPoint + (n : ℂ) * step) :
    Transcendental ℚ OAI.InternalCatalan.catalan := by
  rw [← G_eq_oai]
  intro h
  refine translation_forces_transcendental _ step hne ?_ (algebraic_correction h)
  intro p hp n
  have he := transfer (Polynomial.aeval (correctionPoly t l w) p) (by
    rw [eval_correction, ht, hl, hw]
    exact hp) n
  rwa [eval_correction, moves] at he

end CatalanProof
