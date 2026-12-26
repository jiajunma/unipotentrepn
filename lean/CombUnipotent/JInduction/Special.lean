import CombUnipotent.JInduction.EvenFirst
import CombUnipotent.Cell.Joint

/-! # The strict size test for all even factors of the special label -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Weyl Orbit Symbols
open Analysis (Kind)

variable {p q : Weyl.Pair} {xs : DualPart} {γ : RootType} {s : Kind}

def Oriented (p : Weyl.Pair) := p.1 = p.2 ∨ p.2.card < p.1.card

theorem oriented_of_rows (hp : ∀ i, p.2.rowLen i ≤ p.1.rowLen i) : Oriented p := by
  have hc : p.2.cells ⊆ p.1.cells := by
    rintro ⟨i,j⟩ hij
    exact YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hij).trans_le (hp i))
  exact or_iff_not_imp_right.mpr fun hn ↦
    (YoungDiagram.ext (eq_of_subset_of_card_le hc (le_of_not_gt hn))).symm

theorem special_oriented (h : OrbitInput xs γ) (ho : fullGroup γ = false) :
    Oriented (shapes xs γ ∅) := by
  apply oriented_of_rows
  intro j
  rw [first_shape h, second_shape h, ho]
  have : width xs (2*j+1) ≤ width xs (2*j) := Symbols.width_anti xs (Nat.le_succ (2*j))
  simp only [Bool.false_eq_true, ite_false]
  omega

theorem bad_equal (h : DualOrbit xs (root s)) (ho : Bad.odd s = false) :
    (Bad.shapes (badDiagram h)).1 = (Bad.shapes (badDiagram h)).2 :=
  (Bad.even_half (Bad.uniform h.gl_sorted (Bad.valid_gl h)) ho).1

theorem strict_D (h : OrbitInput xs .D) (hn : xs ≠ []) :
    (shapes xs .D ∅).2.card < (shapes xs .D ∅).1.card := by
  refine (special_oriented h rfl).resolve_left fun he ↦ ?_
  have hv := left_higher_D h hn ∅ ∅
  rw [he] at hv
  exact (lt_irrefl _ hv)

theorem join_comm (p q : Weyl.Pair) : joinRows p q = joinRows q p := by
  have hc (P Q : YoungDiagram) : addRows P Q = addRows Q P := by
    apply Pieri.rows_ext
    intro i
    rw [addRows_row, addRows_row, add_comm]
  exact Prod.ext (hc _ _) (hc _ _)

theorem joined_special (h : DualOrbit xs (root s)) :
    joinRows (Bad.shapes (badDiagram h)) (shapes (good xs s) (root s) ∅) = springerPair h :=
  join_comm _ _

theorem strict_join (he : p.1 = p.2) (hq : q.2.card < q.1.card) :
    (joinRows p q).2.card < (joinRows p q).1.card := by
  simp only [joinRows, addRows_card, he]
  omega

theorem empty_join (p : Weyl.Pair) : joinRows p (⊥,⊥) = p := by
  simp [joinRows, add_empty]

theorem special_D (h : DualOrbit xs .D) :
    (springerPair h).2.card < (springerPair h).1.card ∨
      (goodRows xs .D = [] ∧ springerPair h = Bad.shapes (badDiagram (s := .D) h)) := by
  have hj : joinRows (Bad.shapes (badDiagram (s := .D) h)) (shapes (goodRows xs .D) .D ∅) =
      springerPair h := join_comm _ _
  rw [← hj]
  by_cases hn : goodRows xs .D = []
  · right
    refine ⟨hn,?_⟩
    have he : shapes (goodRows xs .D) .D ∅ = (⊥,⊥) := by
      rw [hn]
      exact D_empty (hn ▸ h.good) (trivialSelection _ _)
    rw [he, empty_join]
  exact Or.inl (strict_join (bad_equal (s := .D) h rfl) (strict_D h.good hn))

end BMSZ.Counting.JInduction
