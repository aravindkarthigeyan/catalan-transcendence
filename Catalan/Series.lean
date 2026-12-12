import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A dilogarithm expression for Catalan's constant

Absolute convergence permits pairing successive terms. Pairing proves
positivity in the real series and cancels the even powers in the difference
of the two dilogarithm series.
-/

namespace CatalanProof

open Complex

/-- Catalan's constant, with the term at zero equal to one. -/
noncomputable def G : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2

/-- The power-series definition of the dilogarithm on the closed unit disk.
Only unit-modulus inputs are used here. -/
noncomputable def Li₂ (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n : ℂ) + 1) ^ 2

private theorem even_terms {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → E}
    (h : Summable f) : Summable (fun n : ℕ => f (2 * n)) :=
  h.comp_injective (show Function.Injective (fun n : ℕ => 2 * n) by
    intro i j h
    dsimp at h
    omega)

private theorem odd_terms {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → E}
    (h : Summable f) : Summable (fun n : ℕ => f (2 * n + 1)) :=
  h.comp_injective (show Function.Injective (fun n : ℕ => 2 * n + 1) by
    intro i j h
    dsimp at h
    omega)

private theorem pair_sum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → E}
    (h : Summable f) :
    (∑' n : ℕ, f n) = ∑' n : ℕ, (f (2 * n) + f (2 * n + 1)) := by
  rw [(even_terms h).tsum_add (odd_terms h)]
  exact (tsum_even_add_odd (f := f) (even_terms h) (odd_terms h)).symm

private theorem p_series : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

theorem summable_G : Summable (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) := by
  apply Summable.of_norm
  simpa [norm_div, norm_pow] using odd_terms p_series

theorem G_pos : 0 < G := by
  rw [G, pair_sum summable_G]
  have hpos (n : ℕ) : 0 < (-1 : ℝ) ^ (2 * n) / (2 * ((2 * n : ℕ) : ℝ) + 1) ^ 2 +
      (-1 : ℝ) ^ (2 * n + 1) / (2 * ((2 * n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    have h : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    rw [pow_succ (-1 : ℝ) (2 * n), h, one_mul, neg_div, ← sub_eq_add_neg]
    push_cast
    apply sub_pos.mpr
    apply one_div_lt_one_div_of_lt (by positivity)
    apply sq_lt_sq' <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ((even_terms summable_G).add (odd_terms summable_G)).tsum_pos
    (fun n => (hpos n).le) 0 (hpos 0)

theorem summable_Li₂ {z : ℂ} (hz : ‖z‖ = 1) :
    Summable (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ 2) := by
  apply Summable.of_norm
  have hp := (summable_nat_add_iff 1).mpr p_series
  simpa only [norm_div, norm_pow, hz, one_pow, ← Nat.cast_add_one,
    Complex.norm_natCast] using hp

theorem li2_I_sub_neg_I : Li₂ I - Li₂ (-I) = 2 * I * (G : ℂ) := by
  have hp := summable_Li₂ norm_I
  have hm := summable_Li₂ (show ‖-I‖ = 1 by simp)
  rw [Li₂, Li₂, ← hp.tsum_sub hm, pair_sum (hp.sub hm)]
  rw [G, Complex.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [pow_succ _ (2 * n + 1), pow_succ _ (2 * n), pow_mul _ 2 n,
    neg_sq, I_sq]
  push_cast
  ring

end CatalanProof

