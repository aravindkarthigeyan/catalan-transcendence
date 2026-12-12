import upstream.CatalanCurve
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis

/-!
# Transcendence of Catalan's constant

The seven arguments below come from the three upstream proof modules.
The path and logarithm comparison data are constructed in this project.
-/

open OAI.NumberTheory.Transcendence
open Curves

namespace CatalanProof

theorem transcendental_catalan : Transcendental ℚ OAI.InternalCatalan.catalan :=
  @transcendental_catalan_of_openai
    CurveTopo.assembled Curves.Perfect.assembled FreeLine.assembled ProGalois.assembled
    CoverReadyQual.assembled Drive.Closure.assembled LoopD.DQual.assembled

/-- Expanded series, independent of the name used for the constant. -/
theorem transcendental_odd_square_sum :
    Transcendental ℚ (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
  transcendental_catalan

#check transcendental_catalan
#print axioms transcendental_catalan
#check transcendental_odd_square_sum
#print axioms transcendental_odd_square_sum

end CatalanProof
