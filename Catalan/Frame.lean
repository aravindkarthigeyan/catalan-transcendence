import Catalan.Bridge
import Catalan.Embedding
import Mathlib.Tactic.DeriveFintype

/-!
# An alternative criterion on the two path blocks

The two logarithmic projections of the length-two path have torsion
endpoint ratios. Their winding numbers vanish on the cyclotomic kernel
at *all* dyadic levels. No formula for the remaining depth-two
Galois coefficient is needed.
-/

noncomputable section
namespace CatalanProof
open Complex Matrix OAI.NumberTheory.Transcendence

/-- Two slots for the logarithm and seven for words of length ≤ 2. -/
inductive Slot
  | base | loop | path | a | b | top (first second : Bool)
  deriving Fintype, DecidableEq

open Slot

/-- The action of the power covers of the multiplicative group.
Only vanishing of the winding residue is used, so loop orientation is immaterial. -/
def Winding (s : ℂ ≃ₐ[ℚ] ℂ) (z : ℂ) (u : ℤ_[2]) : Prop :=
  ∀ (n : ℕ) (x : ℂ), x ^ (2^n : ℕ) = z →
    (s x = x ↔ (2 : ℤ_[2])^n ∣ u)

theorem torsion_winding {s : ℂ ≃ₐ[ℚ] ℂ} {z : ℂ} {u : ℤ_[2]}
    (hs : FixesRoots s) (hw : Winding s z u) (hz : z^4 = 1) : u = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < (2:ℕ)^n by positivity)
  have hf : s x = x := hs x ⟨2^n * 4, by positivity, by rw [pow_mul, hx, hz]⟩
  have hd := (hw n x hx).mp hf
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  simpa using hd

theorem alpha_ratio : ((1 - I) / (1 + I))^4 = 1 := by
  have hn : 1 + I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have h : (1 - I) / (1 + I) = -I := by
    apply (div_eq_iff hn).mpr
    rw [neg_mul, mul_add, mul_one, I_mul_I]
    ring
  rw [h, show (4 : ℕ) = 2*2 by decide, pow_mul, neg_sq, I_sq]
  norm_num

theorem beta_ratio : (I / (-I))^4 = 1 := by
  rw [div_neg, div_self I_ne_zero]
  norm_num

theorem kummer_of_winding {s : ℂ ≃ₐ[ℚ] ℂ} (hs : FixesRoots s) {u : ℤ_[2]}
    (hw : Winding s (1 + I) u) : KummerModTwo s u := by
  have h2 := hw 1 halfLogRoot (by simpa using halfLogRoot_sq)
  rw [pow_one] at h2
  have hu : PadicInt.toZMod u = 0 ↔ (2 : ℤ_[2]) ∣ u := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    norm_num
  unfold KummerModTwo
  by_cases h : PadicInt.toZMod u = 0
  · rw [h, ZMod.val_zero, pow_zero, mul_one]
    exact h2.mpr (hu.mp h)
  have hi : s I = I :=
    hs I ⟨4, by decide, by rw [show (4:ℕ) = 2*2 by decide, pow_mul, I_sq]; norm_num⟩
  have hsq : s halfLogRoot ^ 2 = halfLogRoot ^ 2 := by
    rw [← map_pow, halfLogRoot_sq, map_add, map_one, hi]
  have hn := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left
    (fun he => h (hu.mpr (h2.mp he)))
  have hov : PadicInt.toZMod u = 1 :=
    (show ∀ j : ZMod 2, j ≠ 0 → j = 1 by decide) _ h
  rw [hn, hov, ZMod.val_one, pow_one, mul_neg, mul_one]

/-- Strict filtration increase in the two separate path blocks. -/
def Allowed (i j : Slot) : Prop :=
  (i = loop ∧ j = base) ∨
  ((i = a ∨ i = b) ∧ j = path) ∨
  ((∃ x y, i = top x y) ∧ (j = path ∨ j = a ∨ j = b))

/-- All the geometric input left to supply. The word row is the coefficient
of dt/(1−t) followed by dt/t in a normalized residue basis. -/
structure Frame (K : IntermediateField ℚ ℂ) [NumberField K] where
  overRoots : ∀ s, FixesRoots s → ∀ x ∈ K, s x = x
  V : Drive.Vertex K Slot
  ready : V.Ready False
  continuous : Continuous V.gal
  loop_value : V.P.val loop loop = tau
  log_value : V.P.val loop base = logPoint
  word_value : V.P.val (top false true) path = pathValue
  leading : ∀ x y, ∃ m : ℤ, V.P.val (top false true) (top x y) = tau^2 * m
  transport : ∀ (s : ℂ ≃ₐ[ℚ] ℂ), FixesRoots s → ∀ h : galRes s ∈ GK K,
    let D := atTwo V ⟨galRes s, h⟩ - 1
    (∀ i j, D i j ≠ 0 → Allowed i j) ∧
    Winding s ((1 - I) / (1 + I)) (D a path) ∧
    Winding s (I / (-I)) (D b path) ∧
    Winding s (1 + I) (D loop base)

variable {K : IntermediateField ℚ ℂ} [NumberField K]

def Frame.columns (F : Frame K) : Columns F.V.P.val :=
  ⟨loop, loop, base, top false true, path, F.loop_value, F.log_value, F.word_value⟩

theorem Frame.shape (F : Frame K) (s : ℂ ≃ₐ[ℚ] ℂ)
    (hs : FixesRoots s) (h : galRes s ∈ GK K) :
    F.columns.Shape (atTwo F.V ⟨galRes s, h⟩ - 1) := by
  let D := atTwo F.V ⟨galRes s, h⟩ - 1
  obtain ⟨support, ha, hb, _⟩ := F.transport s hs h
  have hA : D a path = 0 := torsion_winding hs ha alpha_ratio
  have hB : D b path = 0 := torsion_winding hs hb beta_ratio
  have key (i j) (hn : D i j ≠ 0) :
      (i = loop ∧ j = base) ∨
      ((∃ x y, i = top x y) ∧ (j = path ∨ j = a ∨ j = b)) := by
    rcases support i j hn with h₁ | ⟨hi, rfl⟩ | h₃
    · exact .inl h₁
    · rcases hi with rfl | rfl
      · exact False.elim (hn hA)
      · exact False.elim (hn hB)
    · exact .inr h₃
  constructor
  · change D ^ 2 = 0
    rw [pow_two]
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h₁ : D i k = 0
    · rw [h₁, zero_mul]
    by_cases h₂ : D k j = 0
    · rw [h₂, mul_zero]
    have hleft := key i k h₁
    have hright := key k j h₂
    rcases hleft with ⟨_,rfl⟩ | ⟨_,rfl | rfl | rfl⟩ <;>
      rcases hright with ⟨bad,_⟩ | ⟨⟨_,_,bad⟩,_⟩ <;> cases bad
  · intro i
    change D i loop = 0
    by_contra hn
    rcases key i loop hn with ⟨_,bad⟩ | ⟨_,bad | bad | bad⟩ <;> cases bad
  · intro i hi
    change D i base = 0
    by_contra hn
    rcases key i base hn with ⟨he,_⟩ | ⟨_,bad | bad | bad⟩
    · exact hi he
    all_goals cases bad
  · intro i hn
    rcases key i path hn with ⟨_,bad⟩ | ⟨⟨x,y,rfl⟩,_⟩
    · cases bad
    exact F.leading x y

def Frame.toPathData (F : Frame K) : PathData K Slot where
  overRoots := F.overRoots
  V := F.V
  ready := F.ready
  continuous := F.continuous
  c := F.columns
  shape := F.shape
  kummer s hs h := kummer_of_winding hs (F.transport s hs h).2.2.2

/-- An alternative input using winding residues. The main theorem instead
uses the two vertices constructed via the curve comparison. -/
def HasCatalanFrame : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K), Nonempty (Frame K)

theorem catalan_transcendental (transfer : LoopD.DQual) (frames : HasCatalanFrame) :
    Transcendental ℚ OAI.InternalCatalan.catalan := by
  obtain ⟨K, hK, ⟨F⟩⟩ := frames
  obtain ⟨e⟩ := dyadic_embedding
  exact transcendental_of_drive transfer F.toPathData e

end CatalanProof
