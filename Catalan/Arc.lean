import Catalan.Boundary
import Catalan.Orbit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A parabolic arc from −i to i

The arc stays strictly in the open unit disk except at its endpoints.
Both the arc and one minus the arc lie in the domain of the principal logarithm.
-/

namespace CatalanProof

open Complex

noncomputable def arc (r : ℝ) : ℂ := (1 - (r : ℂ)^2)/2 + I*r

theorem arc_left : arc (-1) = -I := by norm_num [arc]

theorem arc_right : arc 1 = I := by norm_num [arc]

private theorem arc_parts (r : ℝ) :
    arc r = (((1 - r^2) / 2 : ℝ) : ℂ) + I*r := by
  simp [arc]

theorem arc_re (r : ℝ) : (arc r).re = (1 - r^2) / 2 := by
  rw [arc_parts]
  simp
  rw [← ofReal_pow, ofReal_re]

theorem arc_im (r : ℝ) : (arc r).im = r := by
  rw [arc_parts]
  simp
  rw [← ofReal_pow, ofReal_im]

theorem arc_norm (r : ℝ) : ‖arc r‖ = (1 + r^2) / 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← normSq_eq_norm_sq, normSq_apply, arc_re, arc_im]
  ring

theorem arc_mem {r : ℝ} (h : r ∈ Set.Icc (-1 : ℝ) 1) :
    arc r ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, arc_norm]
  nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem arc_lt {r : ℝ} (h : r ∈ Set.Ioo (-1 : ℝ) 1) : ‖arc r‖ < 1 := by
  rw [arc_norm]
  nlinarith [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]

theorem arc_slit {r : ℝ} (_h : r ∈ Set.Icc (-1 : ℝ) 1) : arc r ∈ Complex.slitPlane := by
  rw [mem_slitPlane_iff, arc_re, arc_im]
  by_cases hr : r = 0
  · left
    norm_num [hr]
  · exact Or.inr hr

theorem one_sub_arc_slit (r : ℝ) : 1 - arc r ∈ Complex.slitPlane := by
  rw [mem_slitPlane_iff, sub_re, one_re, arc_re]
  exact Or.inl (by nlinarith [sq_nonneg r])

theorem arc_deriv (r : ℝ) : HasDerivAt arc (I - (r : ℂ)) r := by
  have h := hasDerivAt_id' (r : ℂ)
  have hd : HasDerivAt (fun z : ℂ => (1 - z^2)/2 + I*z) (I - (r : ℂ)) (r : ℂ) := by
    convert! (HasDerivAt.div_const (HasDerivAt.const_sub (1 : ℂ) (h.pow 2)) (2 : ℂ)).add
      (HasDerivAt.const_mul I h) using 1
    norm_num
    ring
  exact hd.comp_ofReal

theorem arc_continuous : Continuous arc :=
  continuous_iff_continuousAt.mpr fun r => (arc_deriv r).continuousAt

theorem Li₂_arc_continuous :
    ContinuousOn (fun r => Li₂ (arc r)) (Set.Icc (-1 : ℝ) 1) :=
  Li₂_continuous_disk.comp arc_continuous.continuousOn (fun _ h => arc_mem h)

end CatalanProof
