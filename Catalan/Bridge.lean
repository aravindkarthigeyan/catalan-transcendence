import Catalan.Dyadic

/-!
# Application of OpenAI's qualitative drive transfer interface

This file proves the transfer step given a ready path system. The full
proof supplies its comparison data through the two vertices constructed
in upstream/Frames.lean and upstream/CatalanCurve.lean.
-/

noncomputable section
namespace CatalanProof

open OAI.NumberTheory.Transcendence Matrix Complex

abbrev dyadicPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

def FixesRoots (s : ℂ ≃ₐ[ℚ] ℂ) : Prop :=
  ∀ z : ℂ, (∃ n : ℕ, n ≠ 0 ∧ z ^ n = 1) → s z = z

def halfLogRoot : ℂ := Complex.exp (logPoint / 2)

theorem halfLogRoot_sq : halfLogRoot ^ 2 = 1 + I := by
  have hz : 1 + I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  rw [halfLogRoot, sq, ← Complex.exp_add, add_halves, logPoint, Complex.exp_log hz]

/-- This is the degree-two Kummer action on the chosen square root. -/
def KummerModTwo (s : ℂ ≃ₐ[ℚ] ℂ) (u : ℤ_[2]) : Prop :=
  s halfLogRoot = halfLogRoot * (-1) ^ (PadicInt.toZMod u).val

theorem not_even_of_flip {s : ℂ ≃ₐ[ℚ] ℂ} {u : ℤ_[2]}
    (hk : KummerModTwo s u) (h : s halfLogRoot = -halfLogRoot) :
    ¬ (2 : ℤ_[2]) ∣ u := by
  rintro ⟨v, hv⟩
  have he : PadicInt.toZMod u = 0 := by
    rw [hv, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
  unfold KummerModTwo at hk
  rw [he, ZMod.val_zero, pow_zero, mul_one, h] at hk
  have hn : halfLogRoot ≠ 0 := Complex.exp_ne_zero _
  exact hn (by linear_combination -hk / 2)

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def atTwo (V : Drive.Vertex K ι) (s : GK K) : Matrix ι ι ℤ_[2] :=
  (GeneralLinearGroup.map (ZHat.proj dyadicPrime) (V.gal s)).val

/-- Geometric input to be constructed from the path −i → i on the twice
punctured line and the path 1 → 1+i on the multiplicative group.
The last two fields speak only about the integral representation and its
comparison columns. Neither field mentions polynomial relations. -/
structure PathData (K : IntermediateField ℚ ℂ) [NumberField K] (ι : Type)
    [Fintype ι] [DecidableEq ι] where
  overRoots : ∀ s, FixesRoots s → ∀ x ∈ K, s x = x
  V : Drive.Vertex K ι
  ready : V.Ready False
  continuous : Continuous V.gal
  c : Columns V.P.val
  shape : ∀ (s : ℂ ≃ₐ[ℚ] ℂ), FixesRoots s → ∀ h : galRes s ∈ GK K,
    c.Shape (atTwo V ⟨galRes s, h⟩ - 1)
  kummer : ∀ (s : ℂ ≃ₐ[ℚ] ℂ), FixesRoots s → ∀ h : galRes s ∈ GK K,
    KummerModTwo s ((atTwo V ⟨galRes s, h⟩ - 1) c.loopCol c.logCol)

/-- Apply the transfer theorem to powers of one Galois element. -/
theorem transfer_powers (d : LoopD.DQual) (F : PathData K ι)
    (e : ℤ_[2] →+* ℂ) (s : GK K)
    (f : MvPolynomial (ι × ι) ℚ)
    (h : MvPolynomial.aeval (fun i => F.V.P.val i.1 i.2) f = 0) (n : ℕ) :
    MvPolynomial.aeval (fun i : ι × ι =>
      (F.V.P.val * e.mapMatrix ((atTwo F.V s)^n)) i.1 i.2) f = 0 := by
  have ht := d.rat F.V F.ready F.continuous f h dyadicPrime e (s ^ n)
  rw [map_pow, map_pow, Units.val_mul, Units.val_pow_eq_pow_val] at ht
  rw [map_pow]
  exact ht

/-- The conditional result is stated on the exact series from OpenAI family 005. -/
theorem transcendental_of_drive (d : LoopD.DQual) (F : PathData K ι)
    (e : ℤ_[2] →+* ℂ) : Transcendental ℚ OAI.InternalCatalan.catalan := by
  obtain ⟨s, hs, hflip⟩ := exists_cyclotomic_sign
  have hk : galRes s ∈ GK K := (galRes_mem_GK K).mpr (F.overRoots s hs)
  let g : GK K := ⟨galRes s, hk⟩
  have hu := not_even_of_flip (F.kummer s hs hk) (hflip halfLogRoot halfLogRoot_sq)
  obtain ⟨step, hstep, hm⟩ := F.c.translated (A := atTwo F.V g) (F.shape s hs hk) e hu
  exact of_coordinate_orbit F.c.t F.c.l F.c.w
    (fun i => F.V.P.val i.1 i.2)
    (fun n i => (F.V.P.val * e.mapMatrix ((atTwo F.V g)^n)) i.1 i.2)
    F.c.loop_value F.c.log_value F.c.word_value
    (transfer_powers d F e g) step hstep hm

end CatalanProof
