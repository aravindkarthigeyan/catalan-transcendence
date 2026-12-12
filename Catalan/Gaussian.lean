import Catalan.Comparison
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # The field of definition of the two paths

The Gaussian rationals contain the endpoints and are dense in the complex
plane. Every automorphism fixing roots of unity acts trivially on this field.
-/

namespace CatalanProof

open Complex

noncomputable def gaussian : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {I}

instance : NumberField gaussian := by
  have h : IsIntegral ℚ I := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [I_sq]
    exact isIntegral_one.neg
  have : FiniteDimensional ℚ gaussian := IntermediateField.adjoin.finiteDimensional h
  exact NumberField.of_module_finite ℚ _

theorem gaussian_i : I ∈ gaussian :=
  IntermediateField.mem_adjoin_simple_self ℚ I

theorem gaussian_dense : Dense (gaussian : Set ℂ) := by
  let T := gaussian.toSubfield.topologicalClosure
  have hreal (r : ℝ) : (r : ℂ) ∈ T := by
    have h : Set.range ((↑) : ℚ → ℝ) ⊆ ofReal ⁻¹' (T : Set ℂ) := by
      rintro _ ⟨q, rfl⟩
      change ((q : ℝ) : ℂ) ∈ T
      rw [ofReal_ratCast]
      exact SubfieldClass.ratCast_mem T q
    have hc : IsClosed (ofReal ⁻¹' (T : Set ℂ)) :=
      gaussian.toSubfield.isClosed_topologicalClosure.preimage continuous_ofReal
    exact closure_minimal h hc (Rat.denseRange_cast (𝕜 := ℝ) r)
  have hi : I ∈ T := gaussian.toSubfield.le_topologicalClosure gaussian_i
  intro z
  change z ∈ T
  exact (re_add_im z) ▸ T.add_mem (hreal z.re) (T.mul_mem (hreal z.im) hi)

theorem gaussian_fixed (s : ℂ ≃ₐ[ℚ] ℂ) (hs : FixesRoots s) :
    ∀ x ∈ gaussian, s x = x := by
  have hi : s I = I :=
    hs I ⟨4, by decide, by rw [show (4:ℕ) = 2*2 by decide, pow_mul, I_sq]; norm_num⟩
  have h : s.toAlgHom.comp gaussian.val = gaussian.val := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    obtain rfl : x = I := hx
    exact hi
  exact fun x hx => DFunLike.congr_fun h ⟨x, hx⟩

end CatalanProof
