import Catalan
import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise
import OAI.NumberTheory.Transcendence.Curves.Integrals.Line

/-!
# The parabolic path on the twice-punctured complex line

Invert the reparametrization before differentiating the initial-segment
integrals, so the ODE has the speed and orientation of `arc`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open Curves Analytic Set Filter Topology
open scoped unitInterval

namespace CatalanProof

def punctures : Bool ↪ gaussian where
  toFun b := if b then 1 else 0
  inj' := by intro i j; cases i <;> cases j <;> simp

abbrev complexPoles := poleMap punctures (algebraMap gaussian ℂ)

@[simp] theorem complexPoles_zero : complexPoles false = 0 := by
  change algebraMap gaussian ℂ 0 = 0
  exact map_zero _

@[simp] theorem complexPoles_one : complexPoles true = 1 := by
  change algebraMap gaussian ℂ 1 = 1
  exact map_one _

theorem arc_avoids (r : ℝ) : arc r ∈ poleDomain complexPoles := by
  rw [mem_poleDomain]
  rintro (_ | _)
  · rw [complexPoles_zero, ← norm_pos_iff, arc_norm]
    positivity
  · rw [complexPoles_one]
    intro e
    have h := one_sub_arc_slit r
    rw [e, sub_self] at h
    exact Complex.zero_notMem_slitPlane h

def arcPt (r : ℝ) : poleDomain complexPoles := ⟨arc r, arc_avoids r⟩

def arcPath : Path (arcPt (-1)) (arcPt 1) where
  toFun t := arcPt (2 * (t : ℝ) - 1)
  continuous_toFun := (arc_continuous.comp (show Continuous
    (fun t : unitInterval => 2 * (t : ℝ) - 1) by fun_prop)).subtype_mk _
  source' := by norm_num
  target' := by norm_num

namespace ArcPath

private def shift (r : ℝ) : ℝ := (r + 1) / 2

private theorem branch (r : ℝ) :
    BranchAt (arcPath.extend ∘ shift) (fun s => segmentTo arcPath (shift s)) r :=
  (branchAt_segmentTo arcPath _).comp (show ContinuousAt shift r by unfold shift; fun_prop)

private def chart (z : ℂ) : poleDomain complexPoles := by
  classical
  exact if h : z ∈ poleDomain complexPoles then ⟨z, h⟩ else arcPt 0

private theorem chart_arc (r : ℝ) : chart (arc r) = arcPt r := by
  simp [chart, arc_avoids, arcPt]

private theorem chart_id (r : ℝ) :
    (fun z => (chart z : ℂ)) =ᶠ[𝓝 (arc r)] (fun z => z) := by
  filter_upwards [(poleDomain_open _).mem_nhds (arc_avoids r)] with z hz
  simp [chart, hz]

private theorem chart_hol (r : ℝ) : HolAt chart (arc r) :=
  regAt_subtype.mpr (regAt_id.congr (chart_id r).symm)

private theorem in_chart {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    arcPath.extend ∘ shift =ᶠ[𝓝 r] chart ∘ arc := by
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  have hu : shift s ∈ Icc (0:ℝ) 1 := by
    constructor <;> unfold shift <;> linarith [hs.1, hs.2]
  simp only [Function.comp_apply, Path.extend_apply _ hu, chart_arc]
  change arcPt (2 * shift s - 1) = arcPt s
  unfold shift
  ring_nf

private abbrev Forms := OneForm (poleDomain complexPoles)

private def F (l : List Forms) (r : ℝ) : ℂ :=
  iteratedIntegral (segmentTo arcPath (shift r)) l

private theorem cont (l) : ContinuousOn (F l) (Icc (-1 : ℝ) 1) :=
  fun r _ => (iteratedIntegral_continuousAt (branch r) l).continuousWithinAt

private theorem initial (ω l) : F (ω :: l) (-1) = 0 := by
  rw [F, show shift (-1) = 0 by norm_num [shift], iteratedIntegral_segmentTo_zero,
    iteratedIntegral_refl_cons]

private theorem terminal (l) : F l 1 = iteratedIntegral (.mk arcPath) l := by
  rw [F, show shift 1 = 1 by norm_num [shift], iteratedIntegral_segmentTo_one]

private theorem dF {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (ω l) :
    HasDerivAt (F (ω :: l)) (ω.eval chart (arc r) * F l r * (Complex.I - r)) r :=
  HasPathDerivAt.branch_real (c := arcPath.extend ∘ shift)
    (γ := fun s => segmentTo arcPath (shift s)) (t := r) (p := chart) (u := arc)
    (iteratedIntegral_deriv_cons (segmentTo arcPath (shift r)) ω l)
    (branch r) (chart_hol r) (arc_deriv r) (in_chart hr)

private theorem pole_eval (i : Bool) (r : ℝ) :
    (poleForm complexPoles i).eval chart (arc r) = 1 / (arc r - complexPoles i) := by
  rw [poleForm_eval _ _ (chart_hol r), (chart_id r).deriv_eq, chart_arc]
  simp [arcPt]

abbrev alpha := -poleForm complexPoles true
abbrev beta := poleForm complexPoles false

private theorem system : ArcHolonomy (F [alpha]) (F [beta]) (F [beta, alpha]) where
  ca := cont _
  cb := cont _
  cw := cont _
  ia := initial _ _
  ib := initial _ _
  iw := initial _ _
  da r hr := by
    apply (dF hr alpha []).congr_deriv
    rw [alpha, OneForm.neg_eval, pole_eval, complexPoles_one,
      show F [] r = 1 from iteratedIntegral_nil _, ← div_neg, neg_sub]
    ring
  db r hr := by
    apply (dF hr beta []).congr_deriv
    rw [beta, pole_eval, complexPoles_zero, sub_zero,
      show F [] r = 1 from iteratedIntegral_nil _]
    ring
  dw r hr := by
    apply (dF hr beta [alpha]).congr_deriv
    rw [beta, pole_eval, complexPoles_zero, sub_zero]
    ring

theorem integrals :
    iteratedIntegral (.mk arcPath) [alpha] = firstIntegral 1 ∧
    iteratedIntegral (.mk arcPath) [beta] = secondIntegral 1 ∧
    iteratedIntegral (.mk arcPath) [beta, alpha] = wordIntegral 1 := by
  simp only [← terminal]
  exact ⟨system.endpoint.1.trans integral_system.endpoint.1.symm,
    system.endpoint.2.1.trans integral_system.endpoint.2.1.symm,
    system.endpoint.2.2.trans integral_system.endpoint.2.2.symm⟩

#print axioms integrals

end ArcPath
end CatalanProof
