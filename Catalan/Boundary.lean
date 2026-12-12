import Catalan.Series
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Convex

/-! # Boundary values of the dilogarithm

The same summable majorant works up to the boundary, including both
endpoints of the path used for Catalan's constant.
-/

namespace CatalanProof

open Filter Topology

theorem Li₂_continuous_disk : ContinuousOn Li₂ (Metric.closedBall (0 : ℂ) 1) := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine continuousOn_tsum
    (f := fun (n : ℕ) (z : ℂ) => z ^ (n + 1) / ((n : ℂ) + 1) ^ 2)
    (fun n => ((continuous_id.pow (n + 1)).div_const _).continuousOn)
    ((summable_nat_add_iff 1).mpr hp) ?_
  intro n z hz
  have h : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  simp only [norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) h) (sq_nonneg _)

/-- Continuity along every straight segment in the closed unit disk. -/
theorem Li₂_continuous_segment {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ContinuousOn (fun t : ℝ => Li₂ ((1 - t) • u + t • v)) (Set.Icc 0 1) := by
  have hc : Continuous (fun t : ℝ => (1 - t) • u + t • v) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  apply Li₂_continuous_disk.comp hc.continuousOn
  intro t ht
  apply convex_closedBall (0 : ℂ) 1 (x := u) (y := v)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hu)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem Li₂_tendsto_segment {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    Tendsto (fun t : ℝ => Li₂ ((1 - t) • u + t • v)) (𝓝[Set.Icc 0 1] 1) (𝓝 (Li₂ v)) := by
  simpa using (Li₂_continuous_segment hu hv 1 (Set.right_mem_Icc.mpr zero_le_one)).tendsto

end CatalanProof
