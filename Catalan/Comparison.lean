import Catalan.Lower
import Catalan.Force

/-!
# Recovering transport information from the period relations

Only the action on the logarithm summand needs to be computed.
There are no Galois hypotheses internal to the seven-dimensional
summand, even on its associated graded.
-/

noncomputable section
namespace CatalanProof
open Slot Matrix OAI.NumberTheory.Transcendence

abbrev word : Slot := top false true

/-- Comparison entries for the residue basis with positively normalized loops.
The first two nontrivial path entries are iπ/2 and iπ. -/
structure PeriodRows (P : Matrix Slot Slot ℂ) : Prop where
  loop_value : P loop loop = tau
  log_value : P loop base = logPoint
  word_value : P word path = pathValue
  hone : ∀ j, P path j = if j = path then 1 else 0
  ha : ∀ j, P a j = if j = path then tau / 4 else if j = a then tau else 0
  hb : ∀ j, P b j = if j = path then tau / 2 else if j = b then tau else 0
  leading : ∀ x y, ∃ m : ℤ, P word (top x y) = tau^2 * m

/-- Block separation and the action on just the two logarithmic columns. -/
structure LogBlock (D : Matrix Slot Slot ℤ_[2]) : Prop where
  fixedLoop : ∀ i, D i loop = 0
  logSupport : ∀ i, i ≠ loop → D i base = 0
  disjointBase : D base path = 0
  disjointLoop : D loop path = 0

def Relations (P Q : Matrix Slot Slot ℂ) : Prop :=
  ∀ f : MvPolynomial (Slot × Slot) ℚ, MvPolynomial.aeval (fun i => P i.1 i.2) f = 0 →
    MvPolynomial.aeval (fun i => Q i.1 i.2) f = 0

variable {P : Matrix Slot Slot ℂ} {A : Matrix Slot Slot ℤ_[2]}

/-- Algebraic relations in the comparison matrix force an arithmetic
progression, without any input about the Galois action on words. -/
theorem PeriodRows.moves (rows : PeriodRows P) (e : ℤ_[2] →+* ℂ)
    (bl : LogBlock (A - 1)) (hu : ¬ (2 : ℤ_[2]) ∣ (A - 1) loop base)
    (tr : ∀ n : ℕ, Relations P (P * e.mapMatrix (A^n))) :
    ∃ step : ℂ, step ≠ 0 ∧ ∀ n : ℕ,
      let M := P * e.mapMatrix (A^n)
      2 * M word path - M loop loop * M loop base =
        2 * pathValue - tau * logPoint + (n : ℂ) * step := by
  let D := A - 1
  let E := e.mapMatrix D
  let M := fun n : ℕ => P * e.mapMatrix (A^n)
  have M0 : M 0 = P := by simp [M]
  have succ (n : ℕ) : M (n+1) = M n + M n * E := by
    simp only [M, E, D, pow_succ, map_mul, map_sub, map_one, mul_sub, mul_one, ← mul_assoc]
    abel
  have t (n : ℕ) : M n loop loop = tau := by
    induction n with
    | zero => rw [M0, rows.loop_value]
    | succ n ih =>
      rw [succ, Matrix.add_apply, ih]
      simp [Matrix.mul_apply, E, D, RingHom.mapMatrix_apply, bl.fixedLoop]
  have l (n : ℕ) : (M n * E) loop base = tau * e (D loop base) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single loop]
    · rw [t]; rfl
    · intro j _ hj
      simp [E, D, RingHom.mapMatrix_apply, bl.logSupport j hj]
    · simp
  have low : ∀ i, (i = path ∨ i = a ∨ i = b) → ∀ j,
      (e.mapMatrix A) i j = (1 : Matrix Slot Slot ℂ) i j := by
    apply lower_fixed P _ rows.hone rows.ha rows.hb
    intro i hi j
    have h := force_fixed P (M 1) (tr 1) rows.loop_value (t 1) i j
      (lower_monomials P rows.hone rows.ha rows.hb i hi j)
    simpa only [M, pow_one] using h
  have support (j : Slot) (h : E j path ≠ 0) : ∃ x y, j = top x y := by
    have aux (hj : j = path ∨ j = a ∨ j = b) : False := by
      apply h
      simp only [E, D, map_sub, map_one, Matrix.sub_apply, low j hj, sub_self]
    cases j with
    | base => exact False.elim (h (by simp [E, D, RingHom.mapMatrix_apply, bl.disjointBase]))
    | loop => exact False.elim (h (by simp [E, D, RingHom.mapMatrix_apply, bl.disjointLoop]))
    | path => exact False.elim (aux (.inl rfl))
    | a => exact False.elim (aux (.inr (.inl rfl)))
    | b => exact False.elim (aux (.inr (.inr rfl)))
    | top x y => exact ⟨x, y, rfl⟩
  have each (j : Slot) : ∃ m : ℤ_[2], ∀ n : ℕ, M n word j * E j path = tau^2 * e m := by
    by_cases hz : E j path = 0
    · exact ⟨0, fun _ => by simp [hz]⟩
    obtain ⟨x, y, rfl⟩ := support j hz
    obtain ⟨z, hz'⟩ := rows.leading x y
    refine ⟨z * D (top x y) path, fun n => ?_⟩
    have hc : M n word (top x y) = P word (top x y) := by
      apply force_fixed P (M n) (tr n) rows.loop_value (t n)
      exact ⟨z, 2, by rw [hz']; push_cast; ring⟩
    rw [hc, hz']
    simp [E, RingHom.mapMatrix_apply, mul_assoc]
  choose m hm using each
  let v := ∑ j, m j
  have w (n : ℕ) : (M n * E) word path = tau^2 * e v := by
    rw [Matrix.mul_apply]
    simp only [hm, v, map_sum, Finset.mul_sum]
  refine ⟨tau^2 * e (2*v - D loop base), mul_ne_zero (pow_ne_zero _ tau_ne_zero)
    (odd_displacement e _ _ hu), ?_⟩
  intro n
  change 2 * M n word path - M n loop loop * M n loop base = _
  rw [t]
  induction n with
  | zero => simp [M0, rows.word_value, rows.log_value]
  | succ n ih =>
    rw [succ, Matrix.add_apply, Matrix.add_apply, w, l, Nat.cast_succ, add_mul,
      ← add_assoc, ← ih]
    simp only [map_sub, map_mul, map_ofNat]
    ring

/-- An alternative to Frame. This requires only analytic comparison entries
for the word block. The logarithm action is carried separately. -/
structure ComparisonData (K : IntermediateField ℚ ℂ) [NumberField K] where
  overRoots : ∀ s, FixesRoots s → ∀ x ∈ K, s x = x
  V : Drive.Vertex K Slot
  ready : V.Ready False
  continuous : Continuous V.gal
  rows : PeriodRows V.P.val
  gm : ∀ (s : ℂ ≃ₐ[ℚ] ℂ), FixesRoots s → ∀ h : galRes s ∈ GK K,
    let D := atTwo V ⟨galRes s, h⟩ - 1
    LogBlock D ∧ KummerModTwo s (D loop base)

def HasComparisonData : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K), Nonempty (ComparisonData K)

theorem transcendental_of_comparison (d : LoopD.DQual) (h : HasComparisonData) :
    Transcendental ℚ OAI.InternalCatalan.catalan := by
  obtain ⟨K, hK, ⟨F⟩⟩ := h
  obtain ⟨s, hs, hflip⟩ := exists_cyclotomic_sign
  have hk := (galRes_mem_GK K).mpr (F.overRoots s hs)
  let g : GK K := ⟨galRes s, hk⟩
  obtain ⟨bl, km⟩ := F.gm s hs hk
  obtain ⟨e⟩ := dyadic_embedding
  have tr (n : ℕ) : Relations F.V.P.val (F.V.P.val * e.mapMatrix ((atTwo F.V g)^n)) := by
    intro f hf
    have ht := d.rat F.V F.ready F.continuous f hf dyadicPrime e (g ^ n)
    rw [map_pow, map_pow, Units.val_mul, Units.val_pow_eq_pow_val] at ht
    rw [map_pow]
    exact ht
  have hu := not_even_of_flip km (hflip halfLogRoot halfLogRoot_sq)
  obtain ⟨step, hstep, hm⟩ := F.rows.moves e bl hu tr
  exact of_coordinate_orbit (loop, loop) (loop, base) (word, path)
    (fun i => F.V.P.val i.1 i.2)
    (fun n i => (F.V.P.val * e.mapMatrix ((atTwo F.V g)^n)) i.1 i.2)
    F.rows.loop_value F.rows.log_value F.rows.word_value
    (fun f hf n => tr n f hf) step hstep hm

#check transcendental_of_comparison
#print axioms transcendental_of_comparison
end CatalanProof
