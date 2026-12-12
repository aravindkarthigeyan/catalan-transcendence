import Catalan.Holonomy
import Catalan.Words
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The actual iterated path integral and the final reduction -/
noncomputable section
namespace CatalanProof
open Complex MeasureTheory OAI.NumberTheory.Transcendence Drive

def alphaForm (r : ℝ) : ℂ := (I - r) / (1 - arc r)
def betaForm (r : ℝ) : ℂ := (I - r) / arc r
def integrate (f : ℝ → ℂ) (r : ℝ) : ℂ := ∫ t in (-1 : ℝ)..r, f t

def firstIntegral := integrate alphaForm
def secondIntegral := integrate betaForm
def wordIntegral := integrate fun r => firstIntegral r * betaForm r

theorem alpha_cont : Continuous alphaForm := by
  refine (continuous_const.sub continuous_ofReal).div
    (continuous_const.sub arc_continuous) ?_
  intro r h
  exact zero_notMem_slitPlane (h ▸ one_sub_arc_slit r)

theorem beta_cont : Continuous betaForm := by
  refine (continuous_const.sub continuous_ofReal).div arc_continuous ?_
  intro r h
  have t := arc_norm r
  rw [h, norm_zero] at t
  nlinarith [sq_nonneg r]

theorem integrate_deriv {f : ℝ → ℂ} (h : Continuous f) (r : ℝ) :
    HasDerivAt (integrate f) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem integrate_cont {f : ℝ → ℂ} (h : Continuous f) : Continuous (integrate f) :=
  continuous_iff_continuousAt.mpr fun r => (integrate_deriv h r).continuousAt

theorem integral_system : ArcHolonomy firstIntegral secondIntegral wordIntegral where
  ca := (integrate_cont alpha_cont).continuousOn
  cb := (integrate_cont beta_cont).continuousOn
  cw := (integrate_cont ((integrate_cont alpha_cont).mul beta_cont)).continuousOn
  ia := by simp [firstIntegral, integrate]
  ib := by simp [secondIntegral, integrate]
  iw := by simp [wordIntegral, integrate]
  da r _ := integrate_deriv alpha_cont r
  db r _ := integrate_deriv beta_cont r
  dw r _ := integrate_deriv ((integrate_cont alpha_cont).mul beta_cont) r

/-- An unconditional identity, with the path integral defined above using
Mathlib's Lebesgue integral. -/
theorem catalan_integral_identity :
    2 * wordIntegral 1 - tau * logPoint = 4 * I * (G : ℂ) := by
  rw [integral_system.endpoint.2.2, path_correction]

/-- Interface for the word block constructed in upstream/CatalanCurve.lean.
The three values are concrete interval integrals, with no Catalan
constant in the data. -/
structure PathComparison where
  ι : Type
  [finiteIndex : Fintype ι]
  [decIndex : DecidableEq ι]
  V : Vertex gaussian ι
  e : Letter ≃ ι
  ready : V.Ready False
  cont : Continuous V.gal
  tri : ∀ i j, (letters i).length < (letters j).length → V.P.val (e i) (e j) = 0
  lead : ∀ i j, (letters i).length = (letters j).length →
      V.P.val (e i) (e j) = (List.zipWith normalized (letters i) (letters j)).prod
  ha : V.P.val (e .alpha) (e .nil) = firstIntegral 1
  hb : V.P.val (e .beta) (e .nil) = secondIntegral 1
  hw : V.P.val (e (.pair false true)) (e .nil) = wordIntegral 1

attribute [instance] PathComparison.finiteIndex PathComparison.decIndex

def PathComparison.toWordVertex [Drive.Closure] (F : PathComparison) : WordVertex gaussian :=
  wordOfPath F.V F.e F.ready F.cont F.tri F.lead
    (F.ha.trans integral_system.endpoint.1)
    (F.hb.trans integral_system.endpoint.2.1)
    (F.hw.trans integral_system.endpoint.2.2)

theorem transcendental_of_path_comparison (d : LoopD.DQual) [Drive.Closure]
    (Gm : LogVertex principalLog) (F : PathComparison) :
    Transcendental ℚ (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
  transcendental_of_two_vertices d Gm F.toWordVertex

#print axioms catalan_integral_identity
#check transcendental_of_path_comparison
#print axioms transcendental_of_path_comparison
end CatalanProof
