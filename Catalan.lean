import Catalan.Iterated

/-!
# Catalan's constant

This standalone target exposes the hypotheses used in the reduction.
The specialized period data are constructed in upstream/CatalanCurve.lean.
The complete theorem is in upstream/WithOpenAI.lean.
-/

open OAI.NumberTheory.Transcendence

namespace CatalanProof

#check catalan_integral_identity
#print axioms catalan_integral_identity
#check transcendental_of_path_comparison
#print axioms transcendental_of_path_comparison

/-- The blocks are constructed separately over ℚ(i). -/
theorem transcendental_series_of_vertices (d : LoopD.DQual) [Drive.Closure]
    (Gm : LogVertex principalLog) (W : WordVertex gaussian) :
    Transcendental ℚ (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
  transcendental_of_two_vertices d Gm W

/-- The series version, in the exact notation of OpenAI's family 005. -/
theorem transcendental_catalan_series
    (d : LoopD.DQual) (h : HasCatalanFrame) :
    Transcendental ℚ (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
  catalan_transcendental d h

/-- The real-variable notation used in the accompanying calculation. -/
theorem transcendental_G
    (d : LoopD.DQual) (h : HasCatalanFrame) :
    Transcendental ℚ G := by
  rw [G_eq_oai]
  exact catalan_transcendental d h

#check transcendental_series_of_vertices
#print axioms transcendental_series_of_vertices
#check transcendental_of_comparison
#print axioms transcendental_of_comparison
#check transcendental_catalan_series
#print axioms transcendental_catalan_series
#print axioms transcendental_G
#print axioms li2_I_sub_neg_I
#print axioms dyadic_embedding
#print axioms G_pos

end CatalanProof
