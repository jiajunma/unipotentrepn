import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Unitary.Infinitesimal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-! # Squared lengths of the doubled strings and their strict merge inequality -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.NeutralSquare
open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Orbit

theorem cube_induction (n s : ℤ) (h : 3 * s = n ^ 3 - n) :
    3 * (n ^ 2 + (s + n)) = (n + 1) ^ 3 - (n + 1) := by
  calc 3 * (n ^ 2 + (s + n)) = 3 * s + (3 * n ^ 2 + 3 * n) := by ring
    _ = (n ^ 3 - n) + (3 * n ^ 2 + 3 * n) := by rw [h]
    _ = (n + 1) ^ 3 - (n + 1) := by ring

theorem index_square_sum {n : ℕ} (u : Fin n → ℤ) :
    (((Finset.univ : Finset (Fin n)).val.map u).map (fun z : ℤ ↦ z ^ 2)).sum = ∑ i, u i ^ 2 := by
  rw [Multiset.map_map]
  rfl

theorem positive_tail {xs : List ℕ} (hp : ∀ i ∈ xs, 0 < i) (hn : 0 < xs.length) :
    0 < xs.sum := by
  cases xs with
  | nil => simp at hn
  | cons a t =>
    have ha : 0 < a := hp a (by simp)
    simp only [List.sum_cons]
    exact lt_of_lt_of_le ha (Nat.le_add_right a t.sum)

end BMSZ.Theory.Paper.JAMS.NeutralSquare
