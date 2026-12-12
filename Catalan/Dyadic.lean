import Catalan.Orbit
import Catalan.Sign
import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual

/-!
# From a single integral action to infinitely many conjugate period values

The entries used are one ordinary path of weight two and a logarithmic path
with its loop. The raw weight-two displacement can be arbitrary. Only its
integrality and the parity of the logarithmic displacement are used.
-/

noncomputable section
namespace CatalanProof
open Matrix Complex
open OAI.NumberTheory.Transcendence

theorem odd_displacement (e : ℤ_[2] →+* ℂ) (u m : ℤ_[2]) (hu : ¬ (2 : ℤ_[2]) ∣ u) :
    e (2 * m - u) ≠ 0 := by
  have hn : IsUnit (2 * m - u) := by
    by_contra h
    have hd : (2 : ℤ_[2]) ∣ 2 * m - u := by
      simpa using (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
    exact hu (by simpa using dvd_sub (dvd_mul_right (2 : ℤ_[2]) m) hd)
  exact (hn.map e).ne_zero

theorem linear_powers {R : Type*} [Ring R] (A : R) (h : (A - 1)^2 = 0) (n : ℕ) :
    A^n = 1 + n • (A - 1) := by
  have hmul : (A - 1) * A = A - 1 := by
    rw [pow_two, mul_sub, mul_one, sub_eq_zero] at h
    exact h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, smul_mul_assoc, hmul, succ_nsmul]
    abel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A sparse-column test on the linear part D of an action. The top row
coefficients are integers, including signs arising from the residue basis.
All indices are in a single direct sum. -/
structure Columns (P : Matrix ι ι ℂ) where
  logRow : ι
  loopCol : ι
  logCol : ι
  wordRow : ι
  pathCol : ι
  loop_value : P logRow loopCol = tau
  log_value : P logRow logCol = logPoint
  word_value : P wordRow pathCol = pathValue

namespace Columns
variable {P : Matrix ι ι ℂ} (c : Columns P)

def t : ι × ι := (c.logRow, c.loopCol)
def l : ι × ι := (c.logRow, c.logCol)
def w : ι × ι := (c.wordRow, c.pathCol)

/-- At the cyclotomic kernel the two first integrals of the chosen path
are fixed. The path difference is confined to the length-two columns.
The logarithm difference is a multiple of the loop. -/
structure Shape (D : Matrix ι ι ℤ_[2]) : Prop where
  square : D^2 = 0
  loop : ∀ j, D j c.loopCol = 0
  log : ∀ j, j ≠ c.loopCol → D j c.logCol = 0
  top : ∀ j, D j c.pathCol ≠ 0 → ∃ z : ℤ, P c.wordRow j = tau^2 * z

theorem increments {D : Matrix ι ι ℤ_[2]} (h : c.Shape D) (e : ℤ_[2] →+* ℂ) :
    let B := P * e.mapMatrix D
    B c.logRow c.loopCol = 0 ∧
    B c.logRow c.logCol = tau * e (D c.loopCol c.logCol) ∧
    ∃ m : ℤ_[2], B c.wordRow c.pathCol = tau^2 * e m := by
  dsimp only
  constructor
  · simp [Matrix.mul_apply, RingHom.mapMatrix_apply, h.loop]
  constructor
  · rw [Matrix.mul_apply, Finset.sum_eq_single c.loopCol]
    · simp [RingHom.mapMatrix_apply, c.loop_value]
    · intro j _ hj
      simp [RingHom.mapMatrix_apply, h.log j hj]
    · simp
  · have each (j : ι) : ∃ m : ℤ_[2],
        P c.wordRow j * (e.mapMatrix D) j c.pathCol = tau^2 * e m := by
      by_cases hz : D j c.pathCol = 0
      · exact ⟨0, by simp [RingHom.mapMatrix_apply, hz]⟩
      obtain ⟨z, hz'⟩ := h.top j hz
      refine ⟨z * D j c.pathCol, ?_⟩
      simp [RingHom.mapMatrix_apply, hz', mul_assoc]
    choose m hm using each
    refine ⟨∑ j, m j, ?_⟩
    rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hm j)

theorem translated {A : Matrix ι ι ℤ_[2]} (h : c.Shape (A - 1)) (e : ℤ_[2] →+* ℂ)
    (hu : ¬ (2 : ℤ_[2]) ∣ (A - 1) c.loopCol c.logCol) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ n : ℕ,
      let M := P * e.mapMatrix (A^n)
      2 * M c.wordRow c.pathCol - M c.logRow c.loopCol * M c.logRow c.logCol =
        2 * pathValue - tau * logPoint + (n : ℂ) * s := by
  obtain ⟨ht, hl, m, hw⟩ := c.increments h e
  let u := (A - 1) c.loopCol c.logCol
  refine ⟨tau^2 * e (2*m-u), mul_ne_zero (pow_ne_zero _ tau_ne_zero)
    (odd_displacement e u m hu), ?_⟩
  intro n
  have lin : P * e.mapMatrix (A ^ n) = P + n • (P * e.mapMatrix (A-1)) := by
    rw [linear_powers A h.square, map_add, map_one, map_nsmul, mul_add, mul_one, Matrix.mul_smul]
  dsimp only
  rw [lin]
  simp only [Matrix.add_apply, Matrix.smul_apply, ht, hl, hw, c.loop_value,
    c.log_value, c.word_value]
  simp only [nsmul_eq_mul, map_sub, map_mul, map_ofNat, u]
  ring

end Columns

end CatalanProof
