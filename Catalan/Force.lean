import Catalan.Frame

/-!
Polynomial relations in a comparison matrix determine the low-weight
entries from the single loop period.
-/

namespace CatalanProof
open Slot Matrix

/-- Transfer of rational polynomial relations fixes each rational
multiple of a power of the fixed loop entry. -/
theorem force_fixed (P Q : Matrix Slot Slot ℂ)
    (transfer : ∀ f : MvPolynomial (Slot × Slot) ℚ,
      MvPolynomial.aeval (fun i => P i.1 i.2) f = 0 →
      MvPolynomial.aeval (fun i => Q i.1 i.2) f = 0)
    (ht : P loop loop = tau) (ht' : Q loop loop = tau) (i j : Slot)
    (h : ∃ (q : ℚ) (k : ℕ), P i j = q * tau ^ k) : Q i j = P i j := by
  obtain ⟨q, k, hij⟩ := h
  let f : MvPolynomial (Slot × Slot) ℚ :=
    MvPolynomial.X (i, j) - MvPolynomial.C q * MvPolynomial.X (loop, loop) ^ k
  have hf : MvPolynomial.aeval (fun u : Slot × Slot => P u.1 u.2) f = 0 := by
    simp [f, ht, hij]
  have hq := transfer f hf
  rw [hij]
  simpa [f, ht', sub_eq_zero] using hq

/-- The constant row and the two single-letter rows are all of the
form needed by `force_fixed`. -/
theorem lower_monomials (P : Matrix Slot Slot ℂ)
    (hone : ∀ j, P path j = if j = path then 1 else 0)
    (ha : ∀ j, P a j = if j = path then tau / 4 else if j = a then tau else 0)
    (hb : ∀ j, P b j = if j = path then tau / 2 else if j = b then tau else 0) :
    ∀ i, (i = path ∨ i = a ∨ i = b) → ∀ j,
      ∃ (q : ℚ) (k : ℕ), P i j = q * tau ^ k := by
  intro i hi j
  rcases hi with rfl | rfl | rfl
  · rw [hone]
    split
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 0, by simp⟩
  · rw [ha]
    split
    · exact ⟨1 / 4, 1, by push_cast; ring⟩
    split
    · exact ⟨1, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
  · rw [hb]
    split
    · exact ⟨1 / 2, 1, by push_cast; ring⟩
    split
    · exact ⟨1, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩

end CatalanProof
