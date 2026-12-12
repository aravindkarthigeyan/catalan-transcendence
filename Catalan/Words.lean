import Catalan.Assembly

/-! # From a normalized length-two path to the required word matrix -/
noncomputable section
namespace CatalanProof
open OAI.NumberTheory.Transcendence Drive

def letters : Letter → List Bool
  | .nil => []
  | .alpha => [true]
  | .beta => [false]
  | .pair i j => [i,j]

/-- In the upstream convention the last differential comes first. -/
def toWords : Letter ≃ {l : List Bool // l.length ≤ 2} where
  toFun i := ⟨letters i, by cases i <;> simp [letters]⟩
  invFun w := match w.val with
    | [] => .nil
    | [i] => if i then .alpha else .beta
    | i :: j :: _ => .pair i j
  left_inv i := by cases i <;> rfl
  right_inv := by
    rintro ⟨_ | ⟨i, _ | ⟨j, _ | t⟩⟩, hw⟩
    · rfl
    · cases i <;> rfl
    · rfl
    · simp at hw

def normalized (i j : Bool) : ℂ := if i = j then tau else 0

/-- The leading and triangular hypotheses are exactly the comparison formulas.
The other three scalar values are the integrals along the reference path. -/
def wordOfPath [Drive.Closure] {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Vertex gaussian ι) (e : Letter ≃ ι)
    (hr : V.Ready False) (hc : Continuous V.gal)
    (tri : ∀ i j, (letters i).length < (letters j).length → V.P.val (e i) (e j) = 0)
    (lead : ∀ i j, (letters i).length = (letters j).length →
      V.P.val (e i) (e j) = (List.zipWith normalized (letters i) (letters j)).prod)
    (ha : V.P.val (e .alpha) (e .nil) = tau / 4)
    (hb : V.P.val (e .beta) (e .nil) = tau / 2)
    (hw : V.P.val (e (.pair false true)) (e .nil) = pathValue) :
    WordVertex gaussian where
  V := V.reindex e.symm
  ready := hr.reindex e.symm
  cont := Vertex.continuous_gal_reindex hc e.symm
  empty j := by
    change V.P.val (e .nil) (e j) = _
    cases j
    · exact lead _ _ rfl
    all_goals exact tri _ _ (by simp [letters])
  first j := by
    change V.P.val (e .alpha) (e j) = _
    cases j
    · exact ha
    · rw [lead .alpha .alpha rfl]; simp [letters, normalized]
    · rw [lead .alpha .beta rfl]; simp [letters, normalized]
    · exact tri _ _ (by simp [letters])
  second j := by
    change V.P.val (e .beta) (e j) = _
    cases j
    · exact hb
    · rw [lead .beta .alpha rfl]; simp [letters, normalized]
    · rw [lead .beta .beta rfl]; simp [letters, normalized]
    · exact tri _ _ (by simp [letters])
  value := hw
  leading x y := by
    change ∃ m : ℤ, V.P.val (e (.pair false true)) (e (.pair x y)) = tau^2 * m
    refine ⟨if x = false ∧ y = true then 1 else 0, ?_⟩
    rw [lead (.pair false true) (.pair x y) rfl]
    cases x <;> cases y <;> simp [letters, normalized, pow_two]

#print axioms wordOfPath

end CatalanProof
