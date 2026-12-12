import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Algebra.Hom.Rat
/-! # A cyclotomic sign change
An automorphism of the complex field fixes every root of unity and changes
the sign of both square roots of `1 + I`. This is an algebraic statement;
no continuity of the automorphism is imposed.
-/
namespace CatalanProof

open Complex

private noncomputable abbrev K := algebraicClosure ℚ ℂ

/-- Lift an automorphism of the algebraic numbers by fixing a transcendence basis. -/
private theorem liftAutomorphism (g : K ≃ₐ[ℚ] K) :
    ∃ G : ℂ ≃ₐ[ℚ] ℂ, ∀ t : K, G (t : ℂ) = (g t : ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  let v : s → ℂ := Subtype.val
  let A := Algebra.adjoin K (Set.range v)
  let : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let b : MvPolynomial s K ≃ₐ[K] A := hs.1.aevalEquiv
  let e : A ≃+* A := b.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv s g.toRingEquiv).trans b.toRingEquiv)
  refine ⟨(IsAlgClosure.equivOfEquiv ℂ ℂ e).toRatAlgEquiv, ?_⟩
  intro t
  have h : e (algebraMap K A t) = algebraMap K A (g t) := by
    change b (MvPolynomial.mapEquiv s g.toRingEquiv (b.symm (algebraMap K A t))) = _
    rw [b.symm.commutes]
    change b (MvPolynomial.map g.toRingEquiv.toRingHom (MvPolynomial.C t)) = _
    rw [MvPolynomial.map_C]
    exact b.commutes (g t)
  change IsAlgClosure.equivOfEquiv ℂ ℂ e (algebraMap A ℂ (algebraMap K A t)) =
    algebraMap A ℂ (algebraMap K A (g t))
  rw [IsAlgClosure.equivOfEquiv_algebraMap, h]

private theorem exists_neg_sqrt_two :
    ∃ G : ℂ ≃ₐ[ℚ] ℂ, G (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  let r : K := ⟨(Real.sqrt 2 : ℂ), by
    apply mem_algebraicClosure_iff.mpr
    apply IsIntegral.isAlgebraic
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hsq]
    rw [← map_ofNat (algebraMap ℚ ℂ) 2]
    exact isIntegral_algebraMap⟩
  obtain ⟨g, hg⟩ : ∃ g : K ≃ₐ[ℚ] K, g r ≠ r := by
    by_contra! h
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) r).mpr h
    apply irrational_sqrt_two.ne_rat q
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast]
    have hval := congrArg (fun x : K => (x : ℂ)) hq
    simpa [r] using hval.symm
  obtain ⟨G, hG⟩ := liftAutomorphism g
  refine ⟨G, (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_left ?_⟩
  · rw [← map_pow, hsq, map_ofNat]
  · intro e
    apply hg
    apply Subtype.ext
    exact (hG r).symm.trans e

private theorem root_power (G : ℂ ≃ₐ[ℚ] ℂ) (z : ℂ) (hz : ∃ n : ℕ, n ≠ 0 ∧ z ^ n = 1) :
    ∃ j : ℕ, G z = z ^ j := by
  obtain ⟨n, hn, hzn⟩ := hz
  have h : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hzn⟩
  let : NeZero (orderOf z) := ⟨h.orderOf_pos.ne'⟩
  have e : G z ^ orderOf z = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨j, _, hj⟩ := (IsPrimitiveRoot.orderOf z).eq_pow_of_pow_eq_one e
  exact ⟨j, hj.symm⟩

/-- The commutator construction uses conjugation and the sign change of √2. -/
theorem exists_cyclotomic_sign :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      (∀ z : ℂ, (∃ n : ℕ, n ≠ 0 ∧ z ^ n = 1) → σ z = z) ∧
      ∀ a : ℂ, a ^ 2 = 1 + Complex.I → σ a = -a := by
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  have hc : c I = -I := Complex.conj_I
  have hcr : c (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  obtain ⟨f, hf⟩ := exists_neg_sqrt_two
  obtain ⟨g, hgi, hgr⟩ :
      ∃ g : ℂ ≃ₐ[ℚ] ℂ, g I = I ∧ g (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ) := by
    have hfi : f I ^ 2 = I ^ 2 := by rw [← map_pow, I_sq, map_neg, map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfi with h|h
    · exact ⟨f, h, hf⟩
    · exact ⟨f.trans c, by rw [AlgEquiv.trans_apply, h, map_neg, hc, neg_neg],
        by rw [AlgEquiv.trans_apply, hf, map_neg, hcr]⟩
  refine ⟨(c.trans g).trans (g.trans c).symm, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj⟩ := root_power g z hz
    obtain ⟨k, hk⟩ := root_power c z hz
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply,
      AlgEquiv.trans_apply, hk, hj, map_pow, map_pow, hj, hk, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro a ha
    have ha0 : a ≠ 0 := by
      intro h
      have hi : I = -1 := by
        rw [h, zero_pow (by decide : 2 ≠ 0)] at ha
        exact eq_neg_of_add_eq_zero_right ha.symm
      have hh := I_sq
      rw [hi] at hh
      norm_num at hh
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    have hprod : (c a * a) ^ 2 = (Real.sqrt 2 : ℂ) ^ 2 := by
      rw [hsq, mul_pow, ← map_pow, ha, map_add, map_one, hc, ← sub_eq_add_neg,
        mul_comm, ← sq_sub_sq, I_sq]
      norm_num
    have hp : g (c a * a) = -(c a * a) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod with h|h
      · rw [h, hgr]
      · rw [h, map_neg, hgr]
    have hg : g a ^ 2 = a ^ 2 := by rw [← map_pow, ha, map_add, map_one, hgi]
    have hq : c (g a) * g a = c a * a := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg with h|h
      · rw [h]
      · rw [h, map_neg, neg_mul_neg]
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, map_neg, AlgEquiv.trans_apply,
      AlgEquiv.trans_apply]
    apply mul_right_cancel₀ ((map_ne_zero g).mpr ha0)
    rw [← map_mul, hp, neg_mul, hq]

#print axioms exists_cyclotomic_sign

end CatalanProof
