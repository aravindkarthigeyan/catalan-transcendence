import Catalan.Series
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp

/-!
# Differentiation of the dilogarithm on the open unit disk

On every smaller disk the derivatives are dominated by a geometric
series. Differentiating there and summing the logarithm series gives
the branch determined by the original power series.
-/

namespace CatalanProof

/-- The differentiated series is valid even at the center of the disk. -/
theorem Li₂_deriv_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt Li₂ (∑' n : ℕ, z ^ n / ((n : ℂ) + 1)) z := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  let f := fun (n : ℕ) (w : ℂ) => w ^ (n + 1) / ((n : ℂ) + 1) ^ 2
  let g := fun (n : ℕ) (w : ℂ) => w ^ n / ((n : ℂ) + 1)
  refine hasDerivAt_tsum_of_isPreconnected (g := f) (g' := g)
    (summable_geometric_of_lt_one hr0.le hr) Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected ?_ ?_ (Metric.mem_ball_self hr0) ?_ ?_
  · intro n w _
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply ((hasDerivAt_pow (n + 1) w).div_const (((n : ℂ) + 1) ^ 2)).congr_deriv
    dsimp only [g]
    rw [Nat.cast_add_one, Nat.add_sub_cancel]
    field_simp
  · intro n w hw
    have hwr : ‖w‖ < r := by simpa [Metric.mem_ball] using hw
    dsimp only [g]
    rw [norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    exact (div_le_self (by positivity) (by simp)).trans
      (pow_le_pow_left₀ (norm_nonneg w) hwr.le n)
  · simp [f]
  · simpa [Metric.mem_ball] using hzr

/-- The first-order differential equation for the power-series branch of Li₂. -/
theorem Li₂_deriv {z : ℂ} (hz : ‖z‖ < 1) (hne : z ≠ 0) :
    HasDerivAt Li₂ (-Complex.log (1 - z) / z) z := by
  apply (Li₂_deriv_series hz).congr_deriv
  rw [← ((Complex.hasSum_taylorSeries_neg_log' hz).div_const z).tsum_eq]
  apply tsum_congr
  intro n
  rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ hne]

end CatalanProof
