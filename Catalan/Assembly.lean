import Catalan.Gaussian
import Catalan.Kummer
import Catalan.Blocks

/-! # Assembly over the Gaussian rationals -/

noncomputable section
namespace CatalanProof
open Complex OAI.NumberTheory.Transcendence PadicLogarithms

theorem one_add_i_ne_zero : 1 + I ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr

def principalLog : LogData gaussian Unit where
  alpha _ := ⟨1 + I, by
    apply mem_algebraicClosure_iff.mpr
    apply IsIntegral.isAlgebraic
    refine isIntegral_one.add ?_
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [I_sq]
    exact isIntegral_one.neg⟩
  mem _ := gaussian.add_mem gaussian.one_mem gaussian_i
  ell _ := logPoint
  exp_ell _ := Complex.exp_log one_add_i_ne_zero

theorem principalLog_nontrivial : principalLog.alpha () ≠ 1 := by
  intro h
  have he : 1 + I = 1 := congrArg (fun z : qbar => (z : ℂ)) h
  exact I_ne_zero (add_left_cancel (he.trans (add_zero _).symm))

def assemble [Drive.Closure] (G : LogVertex principalLog) (W : WordVertex gaussian) :
    ComparisonData gaussian where
  overRoots := gaussian_fixed
  V := joint G W
  ready := joint_ready G W
  continuous := joint_cont G W
  rows := joint_rows G W rfl
  gm s hs h := by
    obtain ⟨bl, hk⟩ := joint_log G W ⟨galRes s, h⟩ (cyc_of_fixes s hs)
    exact ⟨bl, kummer_of_mod principalLog rfl s h _ hk⟩

/-- Direct statement of the geometric reduction. The two path constructions
are separate, and the seven-dimensional one has no prescribed Galois entries. -/
theorem transcendental_of_two_vertices (d : LoopD.DQual) [Drive.Closure]
    (G : LogVertex principalLog) (W : WordVertex gaussian) :
    Transcendental ℚ OAI.InternalCatalan.catalan :=
  transcendental_of_comparison d ⟨gaussian, inferInstance, ⟨assemble G W⟩⟩

#check transcendental_of_two_vertices
#print axioms transcendental_of_two_vertices
#print axioms gaussian_dense
end CatalanProof
