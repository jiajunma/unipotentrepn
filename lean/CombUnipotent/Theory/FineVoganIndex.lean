import CombUnipotent.Theory.FineVoganDiagonal
import CombUnipotent.Theory.FineRefine

/-! # Reconciliation of the two exterior indices with the Cartan sign -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open Orbit FineCartan
variable {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s))
    (a : Bad.PAP (badDiagram h) s)

theorem trivial_sum {J : Type} [Fintype J] (n : J → ℕ) (σ : J → Bool) :
    (∑ j, if σ j then 0 else n j) = trivialRank n σ := by
  unfold trivialRank
  rw [← Finset.sum_subtype (Finset.univ.filter fun j ↦ σ j = false) (by simp) n,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases σ j <;> simp

theorem bound : rank h a ≤ nb xs s := by
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun j ↦ labels h a j = false)
    (bad xs s).get
  exact le_trans (Nat.le_add_right _ _) (hsum.trans (sum_lengths _)).le

/-- The number of trivial coordinates indexes the complementary wedge degree. -/
def slot : Fin (Fintype.card (Fin (nb xs s)) + 1) :=
  ⟨rank h a,by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (bound h a)⟩

theorem singleton_sum {n l : ℕ} (hl : l ≤ n) :
    (∑ j : Fin (ones n).length, if (paint n l).sign j then 0 else (ones n).get j) = l := by
  have hs : l ≤ (ones n).length := (len n).symm ▸ hl
  have he := Fintype.card_fin_lt_of_le hs
  rw [Fintype.card_subtype,Finset.card_filter] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  simp only [sign,FineCartan.width,decide_eq_true_eq]
  split_ifs <;> omega

theorem full_sum :
    (∑ j : Fin (ones (nb xs s)).length,
      if (paint (nb xs s) (rank h a)).sign j then 0 else (ones _).get j) = rank h a :=
  singleton_sum (bound h a)

theorem bottom_sum :
    (∑ j : Fin (bad xs s).length,
      if (underlying (badDiagram h) s a).sign j then 0 else (bad xs s).get j) = rank h a :=
  trivial_sum (bad xs s).get (labels h a)

end BMSZ.Theory.FineVogan
