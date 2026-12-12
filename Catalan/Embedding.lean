import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
An abstract embedding of the dyadic integers into the complex field.
This argument makes no compatibility claim for the two topologies.
-/

namespace CatalanProof

open Cardinal

/-- The rational Cauchy sequences give an upper bound, and completeness
of the nontrivially normed field gives the matching lower bound. -/
private theorem padic_card (p : ℕ) [Fact p.Prime] : #(ℚ_[p]) = 𝔠 := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField _)
  calc
    #(ℚ_[p]) ≤ #(CauSeq ℚ (padicNorm p)) := mk_quotient_le
    _ ≤ #(ℕ → ℚ) := mk_subtype_le (IsCauSeq (padicNorm p))
    _ = 𝔠 := by rw [mk_arrow, lift_id, lift_id, mk_eq_aleph0 ℚ, mk_nat, aleph0_power_aleph0]

/-- Embed the entire dyadic field via its algebraic closure. -/
theorem dyadic_field_embedding : Nonempty (ℚ_[2] →+* ℂ) := by
  have h : #(AlgebraicClosure ℚ_[2]) = #ℂ := by
    rw [mk_complex]
    refine le_antisymm ?_ (continuum_le_cardinal_of_module ℚ_[2] _)
    refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] _).trans ?_
    exact max_le (padic_card 2).le aleph0_lt_continuum.le
  have hC : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hC (Cardinal.eq.mp h.symm)
  exact ⟨e.symm.toRingHom.comp (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]))⟩

/-- Restrict a field embedding to the ring of dyadic integers. -/
theorem dyadic_embedding : Nonempty (ℤ_[2] →+* ℂ) := by
  obtain ⟨ι⟩ := dyadic_field_embedding
  exact ⟨ι.comp PadicInt.Coe.ringHom⟩

end CatalanProof
