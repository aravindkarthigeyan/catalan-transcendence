import Catalan.Comparison
import OAI.NumberTheory.Transcendence.Drive.Operations
import OAI.NumberTheory.Transcendence.PadicLogarithms.LogData

/-! # Separate the two geometric constructions and reindex the direct sum -/
noncomputable section
namespace CatalanProof
open Slot Matrix OAI.NumberTheory.Transcendence Drive PadicLogarithms

/-- Empty word, two length-one words, four length-two words. -/
inductive Letter
  | nil | alpha | beta | pair (i j : Bool)
  deriving Fintype, DecidableEq

def index : (Fin 2 ⊕ Letter) ≃ Slot where
  toFun
    | .inl i => if i = 0 then loop else base
    | .inr .nil => path
    | .inr .alpha => a
    | .inr .beta => b
    | .inr (.pair i j) => top i j
  invFun
    | loop => .inl 0
    | base => .inl 1
    | path => .inr .nil
    | a => .inr .alpha
    | b => .inr .beta
    | top i j => .inr (.pair i j)
  left_inv := by
    rintro (i | j)
    · fin_cases i <;> rfl
    · cases j <;> rfl
  right_inv i := by cases i <;> rfl

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- All required data for the seven-dimensional summand are complex periods
and the general readiness and continuity properties. -/
structure WordVertex (K : IntermediateField ℚ ℂ) [NumberField K] where
  V : Vertex K Letter
  ready : V.Ready False
  cont : Continuous V.gal
  empty : ∀ j, V.P.val .nil j = if j = .nil then 1 else 0
  first : ∀ j, V.P.val .alpha j =
    if j = .nil then tau / 4 else if j = .alpha then tau else 0
  second : ∀ j, V.P.val .beta j =
    if j = .nil then tau / 2 else if j = .beta then tau else 0
  value : V.P.val (.pair false true) .nil = pathValue
  leading : ∀ x y, ∃ m : ℤ, V.P.val (.pair false true) (.pair x y) = tau^2 * m

/-- The exact finite Kummer matrices in the order used by GM.wordEquiv. -/
structure LogVertex (L : LogData K Unit) where
  V : Vertex K (Fin 2)
  ready : V.Ready False
  cont : Continuous V.gal
  p00 : V.P.val 0 0 = tau
  p01 : V.P.val 0 1 = L.ell ()
  action : ∀ n : ℕ, [NeZero n] → ∀ g : GK K,
    (V.galMod n g).val = !![(modCyc n g).val, L.kum n g (); 0, 1]

variable {L : LogData K Unit} (G : LogVertex L) (W : WordVertex K)

def joint : Vertex K Slot := (G.V.sum W.V).reindex index

theorem joint_ready [Drive.Closure] : (joint G W).Ready False :=
  (G.ready.sum W.ready).reindex index

theorem joint_cont : Continuous (joint G W).gal :=
  Vertex.continuous_gal_reindex (Vertex.continuous_gal_sum G.cont W.cont) index

theorem joint_rows (hl : L.ell () = logPoint) : PeriodRows (joint G W).P.val := by
  constructor
  · exact G.p00
  · exact G.p01.trans hl
  · exact W.value
  · intro j
    cases j <;> simp [joint, index, Groups.glReindex_val, Groups.glSum_val, W.empty]
  · intro j
    cases j <;> simp [joint, index, Groups.glReindex_val, Groups.glSum_val, W.first]
  · intro j
    cases j <;> simp [joint, index, Groups.glReindex_val, Groups.glSum_val, W.second]
  · exact W.leading

theorem joint_log (g : GK K) (hc : ∀ n : ℕ, [NeZero n] → (modCyc n g).val = 1) :
    let D := atTwo (joint G W) g - 1
    LogBlock D ∧ PadicInt.toZMod (D loop base) = L.kum 2 g () := by
  have h00 : (G.V.gal g).val 0 0 = 1 := by
    apply ZHat.eq_of_mod
    intro n hn
    rw [map_one]
    change (G.V.galMod n g).val 0 0 = 1
    rw [G.action]
    exact hc n
  have h10 : (G.V.gal g).val 1 0 = 0 := by
    apply ZHat.eq_of_mod
    intro n hn
    rw [map_zero]
    change (G.V.galMod n g).val 1 0 = 0
    rw [G.action]
    rfl
  have h11 : (G.V.gal g).val 1 1 = 1 := by
    apply ZHat.eq_of_mod
    intro n hn
    rw [map_one]
    change (G.V.galMod n g).val 1 1 = 1
    rw [G.action]
    rfl
  have h01 : ZHat.mod 2 ((G.V.gal g).val 0 1) = L.kum 2 g () := by
    change (G.V.galMod 2 g).val 0 1 = _
    rw [G.action]
    rfl
  have h01' := (ZHat.mod_prime dyadicPrime ((G.V.gal g).val 0 1)).symm.trans h01
  dsimp only
  constructor
  · constructor
    · intro i
      cases i <;> simp [Matrix.sub_apply, atTwo, joint,
        Groups.glReindex_val, Groups.glSum_val, index, h00, h10]
    · intro i hi
      cases i <;> simp [Matrix.sub_apply, atTwo, joint,
        Groups.glReindex_val, Groups.glSum_val, index, h11] at *
    · simp [Matrix.sub_apply, atTwo, joint,
        Groups.glReindex_val, Groups.glSum_val, index]
    · simp [Matrix.sub_apply, atTwo, joint,
        Groups.glReindex_val, Groups.glSum_val, index]
  · rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide : loop ≠ base), sub_zero]
    exact h01'

end CatalanProof
