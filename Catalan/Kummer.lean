import Catalan.Comparison
import OAI.NumberTheory.Transcendence.PadicLogarithms.LogData

/-!
The finite Kummer cocycle at level two records the sign of the chosen
square root. Automorphisms fixing the roots of unity have trivial
cyclotomic character at every finite level.
-/

namespace CatalanProof

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PadicLogarithms

theorem cyc_of_fixes (s : ℂ ≃ₐ[ℚ] ℂ) (hs : FixesRoots s) (n : ℕ) [NeZero n] :
    (modCyc n (galRes s)).val = 1 := by
  apply injective_tateChar n
  rw [← gal_tateRoot, tateChar_one]
  apply Subtype.ext
  rw [coe_galRes]
  refine hs _ ⟨n, NeZero.ne n, ?_⟩
  change (qbar.val (tateRoot n)) ^ n = 1
  rw [← map_pow, tateRoot_pow, map_one]

private theorem tateChar_two (a : ZMod 2) :
    (tateChar 2 a : ℂ) = (-1 : ℂ) ^ a.val := by
  have ht := tateChar_natCast 2 a.val
  rw [ZMod.natCast_zmod_val, (isPrimitiveRoot_tateRoot 2).eq_neg_one_of_two_right] at ht
  change qbar.val (tateChar 2 a) = _
  rw [ht, map_pow, map_neg, map_one]

theorem kummer_of_mod {K : IntermediateField ℚ ℂ} [NumberField K]
    (L : LogData K Unit) (hL : L.ell () = logPoint)
    (s : ℂ ≃ₐ[ℚ] ℂ) (h : galRes s ∈ GK K) (u : ℤ_[2])
    (hu : PadicInt.toZMod u = L.kum 2 ⟨galRes s, h⟩ ()) : KummerModTwo s u := by
  let σ : GK K := ⟨galRes s, h⟩
  have hr : (L.root 2 () : ℂ) = halfLogRoot := by
    rw [L.coe_root, hL, halfLogRoot, Nat.cast_ofNat]
  have hg := congrArg qbar.val (L.gal_root 2 σ ())
  rw [map_mul] at hg
  change (galRes s (L.root 2 ()) : ℂ) =
    (L.root 2 () : ℂ) * (tateChar 2 (L.kum 2 σ ()) : ℂ) at hg
  rw [coe_galRes, hr, tateChar_two] at hg
  unfold KummerModTwo
  rw [hu]
  exact hg

end CatalanProof
