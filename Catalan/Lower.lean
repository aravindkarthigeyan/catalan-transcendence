import Catalan.Frame

/-! # Recovering three rows of the transport matrix

The path and the two logarithmic rows form a triangular block with
diagonal entries 1, τ, τ. Equality after comparison determines the same
three rows of the transport, with no constraints on the other rows.
-/

namespace CatalanProof

open Slot Matrix

theorem lower_fixed (P B : Matrix Slot Slot ℂ)
    (hone : ∀ j, P path j = if j = path then 1 else 0)
    (ha : ∀ j, P a j = if j = path then tau / 4 else if j = a then tau else 0)
    (hb : ∀ j, P b j = if j = path then tau / 2 else if j = b then tau else 0)
    (hfix : ∀ i, (i = path ∨ i = a ∨ i = b) → ∀ j, (P * B) i j = P i j) :
    ∀ i, (i = path ∨ i = a ∨ i = b) → ∀ j, B i j = (1 : Matrix Slot Slot ℂ) i j := by
  let D := B - 1
  have kill (i : Slot) (hi : i = path ∨ i = a ∨ i = b) (j : Slot) :
      (P * D) i j = 0 := by
    rw [show D = B - 1 from rfl, mul_sub, mul_one, Matrix.sub_apply, hfix i hi j, sub_self]
  have hp (j : Slot) : D path j = 0 := by
    simpa [Matrix.mul_apply, hone, ite_mul] using kill path (.inl rfl) j
  have row (i : Slot) (hi : i = a ∨ i = b) (x : ℂ)
      (h : ∀ k, P i k = if k = path then x else if k = i then tau else 0)
      (j : Slot) : D i j = 0 := by
    have split (k : Slot) :
        P i k = (if k = path then x else 0) + (if k = i then tau else 0) := by
      rw [h]
      by_cases hk : k = path
      · rcases hi with rfl | rfl <;> simp [hk]
      · simp [hk]
    apply (mul_eq_zero.mp _).resolve_left tau_ne_zero
    simpa [Matrix.mul_apply, split, add_mul, Finset.sum_add_distrib, ite_mul, hp] using
      kill i (.inr hi) j
  intro i hi j
  apply sub_eq_zero.mp
  change D i j = 0
  rcases hi with rfl | rfl | rfl
  · exact hp j
  · exact row a (.inl rfl) _ ha j
  · exact row b (.inr rfl) _ hb j

end CatalanProof
