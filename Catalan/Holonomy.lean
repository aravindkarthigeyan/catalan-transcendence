import Catalan.Arc
import Catalan.Derivative
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Evaluate a normalized iterated integral along a fixed arc

No branch choice at zero is required. The path meets the unit circle at its
endpoints only. The two letters are dz/(1-z) and dz/z, in that time order.
-/
noncomputable section
namespace CatalanProof
open Complex Set

private theorem primitive_unique {f g w : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (df : ∀ r ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (w r) r)
    (dg : ∀ r ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (w r) r)
    (hi : f (-1) = g (-1)) : EqOn f g (Icc (-1) 1) := by
  have hz (r) (hr : r ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (f - g) 0 r := by
    simpa using (df r hr).sub (dg r hr)
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (-1 : ℝ) 1).isPreconnected
    (show DifferentiableOn ℝ (f - g) (Ioo (-1) 1) from
      fun r hr => (hz r hr).differentiableAt.differentiableWithinAt)
    (fun {x} hx => (hz x hx).deriv)
  have he : EqOn (f - g) (fun _ => c) (Ioo (-1) 1) := fun {_} h => hc _ h
  have h := he.of_subset_closure (hf.sub hg) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])
  have hc0 : c = 0 := by
    have h0 := h (show (-1 : ℝ) ∈ Icc (-1) 1 by norm_num)
    simpa [hi] using h0.symm
  exact fun {r} hr => sub_eq_zero.mp ((h hr).trans hc0)

theorem log_difference : logPoint - log (1-I) = tau / 4 := by
  have hn : 1-I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have neg : arg (1-I) < 0 := arg_neg_iff.mpr (by simp)
  have hp : I * (1-I) = 1+I := by rw [mul_sub, mul_one, I_mul_I]; ring
  have he := (log_mul_eq_add_log_iff I_ne_zero hn).mpr (by
    rw [arg_I, mem_Ioc]
    constructor <;> linarith [neg_pi_lt_arg (1-I), Real.pi_pos])
  rw [hp, log_I] at he
  rw [logPoint, he, tau]
  ring

/-- Initial conditions and differential equations for the three holonomy
coefficients along the arc. -/
structure ArcHolonomy (A B W : ℝ → ℂ) : Prop where
  ca : ContinuousOn A (Icc (-1) 1)
  cb : ContinuousOn B (Icc (-1) 1)
  cw : ContinuousOn W (Icc (-1) 1)
  ia : A (-1) = 0
  ib : B (-1) = 0
  iw : W (-1) = 0
  da : ∀ r ∈ Ioo (-1 : ℝ) 1, HasDerivAt A ((I - r) / (1 - arc r)) r
  db : ∀ r ∈ Ioo (-1 : ℝ) 1, HasDerivAt B ((I - r) / arc r) r
  dw : ∀ r ∈ Ioo (-1 : ℝ) 1, HasDerivAt W (A r * ((I - r) / arc r)) r

variable {A B W : ℝ → ℂ} (h : ArcHolonomy A B W)
include h

theorem ArcHolonomy.first :
    EqOn A (fun r => logPoint - log (1 - arc r)) (Icc (-1) 1) := by
  refine primitive_unique h.ca ?_ h.da ?_ ?_
  · have hc : Continuous (fun r => (1 : ℂ) - arc r) := continuous_const.sub arc_continuous
    exact continuousOn_const.sub (fun x _ =>
      (hc.continuousAt.clog (one_sub_arc_slit x)).continuousWithinAt)
  · intro r _
    have t := ((arc_deriv r).const_sub 1).clog_real (one_sub_arc_slit r)
    apply (t.const_sub logPoint).congr_deriv
    ring
  · simp [arc_left, h.ia, logPoint]

theorem ArcHolonomy.second :
    EqOn B (fun r => log (arc r) - log (-I)) (Icc (-1) 1) := by
  refine primitive_unique h.cb ?_ h.db ?_ ?_
  · exact ContinuousOn.sub (fun x hx =>
      ((continuousAt_clog (arc_slit hx)).comp arc_continuous.continuousAt).continuousWithinAt)
      continuousOn_const
  · intro r hr
    exact ((arc_deriv r).clog_real (arc_slit (Ioo_subset_Icc_self hr))).sub_const _
  · simp [arc_left, h.ib]

theorem ArcHolonomy.word_eq :
    EqOn W (fun r => Li₂ (arc r) - Li₂ (-I) + B r * logPoint) (Icc (-1) 1) := by
  refine primitive_unique h.cw ((Li₂_arc_continuous.sub continuousOn_const).add
    (h.cb.mul continuousOn_const)) h.dw ?_ ?_
  · intro r hr
    have hx := Ioo_subset_Icc_self hr
    have hn : arc r ≠ 0 := fun he => zero_notMem_slitPlane (he ▸ arc_slit hx)
    have hd := (Li₂_deriv (arc_lt hr) hn).comp r (arc_deriv r)
    apply ((hd.sub_const (Li₂ (-I))).add ((h.db r hr).mul_const logPoint)).congr_deriv
    rw [h.first hx]
    ring
  · simp [arc_left, h.iw, h.ib]

theorem ArcHolonomy.endpoint :
    A 1 = tau / 4 ∧ B 1 = tau / 2 ∧ W 1 = pathValue := by
  have h1 : (1 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have hb : B 1 = tau / 2 := by
    simp only [h.second h1, arc_right, log_I, log_neg_I, tau]
    ring
  refine ⟨?_, hb, ?_⟩
  · simp only [h.first h1, arc_right, log_difference]
  · simp only [h.word_eq h1, arc_right, hb, pathValue, tau]
    ring

#print axioms ArcHolonomy.endpoint

end CatalanProof
