import CombUnipotent.Theory.MixedParameterLinearModel

/-! # Signs on repeated real blocks are a final interval -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open TypeA
variable {xs : DualPart} {hs : xs.SortedGE} {p q : AR (diagram xs hs)}

theorem column (p : AR (diagram xs hs)) (i : Fin xs.length) :
    p.sign i = true ↔ p.erase.val.colLen i < xs.get i := by
  rw [p.sign_iff,column_diagram,List.getD_eq_getElem _ _ i.prop]
  rfl

theorem suffix (p : AR (diagram xs hs)) {i j : Fin xs.length}
    (h : i ≤ j) (e : xs.get i = xs.get j) (a : p.sign i = true) : p.sign j = true := by
  rw [column,e] at a
  exact (column p j).mpr (lt_of_le_of_lt (p.erase.val.colLen_anti _ _ h) a)

def negative (p : AR (diagram xs hs)) (n : ℕ) :=
  Finset.univ.filter (fun i : Fin xs.length ↦ xs.get i = n ∧ p.sign i = true)

theorem negative_iff (p : AR (diagram xs hs)) (n : ℕ) (i : Fin xs.length) :
    i ∈ negative p n ↔ xs.get i = n ∧ p.sign i = true := by
  simp [negative]

theorem count_strict (i : Fin xs.length) (a : p.sign i = true) (b : q.sign i ≠ true) :
    (negative q (xs.get i)).card < (negative p (xs.get i)).card := by
  have sub : negative q (xs.get i) ⊆ negative p (xs.get i) := by
    intro j hj
    obtain ⟨e,c⟩ := (negative_iff _ _ _).mp hj
    rcases le_total i j with h|h
    · exact (negative_iff _ _ _).mpr ⟨e,suffix p h e.symm a⟩
    · exact (b (suffix q h e c)).elim
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset sub).mpr
    ⟨i,(negative_iff _ _ _).mpr ⟨rfl,a⟩,fun h ↦ b ((negative_iff _ _ _).mp h).2⟩

theorem counts_injective (h : ∀ n, (negative p n).card = (negative q n).card) : p = q := by
  apply AR.sign_inj
  funext i
  rw [Bool.eq_iff_iff]
  by_cases hi : i < xs.length
  · constructor
    · intro a
      by_contra b
      exact (count_strict (p := p) (q := q) ⟨i,hi⟩ a b).ne (h _).symm
    · intro b
      by_contra a
      exact (count_strict (p := q) (q := p) ⟨i,hi⟩ b a).ne (h _)
  rw [p.sign_iff,q.sign_iff,column_diagram,List.getD_eq_default _ _ (not_lt.mp hi)]
  simp

end Segment

end BMSZ.Theory.MixedParameter
