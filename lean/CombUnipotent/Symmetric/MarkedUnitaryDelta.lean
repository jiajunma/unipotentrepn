import CombUnipotent.Symmetric.MarkedDelta
import CombUnipotent.Symmetric.MarkedProfile

/-! # The unitary imaginary correction has the parity of the number of other singles -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Finset
open scoped Classical

variable {n : ℕ} (x : Marked n) (o : S n) (C : Fin n → Fin n → Prop) (i : Fin n)

def singles := univ.filter (fun k ↦ x.partner k = k)

theorem singles_card :
    x.singles.card = Fintype.card (x.Solo false) + Fintype.card (x.Solo true) := by
  have h := x.singles.card_filter_add_card_filter_not (fun i ↦ x.plus i = false)
  rw [Fintype.card_subtype, Fintype.card_subtype]
  simpa [singles, filter_filter] using h.symm

theorem rank_singles : 2 * x.profile.t + x.singles.card = n := by
  rw [singles_card, ← add_assoc]
  exact x.total

theorem unitary_moved (h : x.partner i ≠ i) : x.delta2 true o C i = 0 := by
  rw [delta2_sum]
  exact sum_eq_zero fun j _ ↦ x.contribution_zero _ _ _ _ _
    (fun he ↦ h ((x.unitary_iff _ _).mp he).2.1)

theorem unitary_neighbours (h : x.partner i = i) :
    univ.filter (x.imaginary true i) = x.singles.erase i := by
  ext j
  simp [singles, unitary_iff, h, ne_comm]

theorem unitary_congr (h : x.partner i = i) :
    Even (x.delta2 true o C i - ((x.singles.erase i).card : ℤ)) := by
  rw [delta2_sum, ← x.unitary_neighbours i h, ← sum_boole, ← sum_sub_distrib]
  apply even_sum
  intro j _
  by_cases ha : x.imaginary true i j
  · rcases x.contribution_unit true o C i j ha with e | e <;>
      norm_num [ha, e, Int.even_iff]
  · simp [ha, x.contribution_zero true o C i j ha]

/-- Congruence on singles and exact vanishing on the complex factors. -/
theorem unitary_delta :
    if x.partner i = i then x.delta2 true o C i % 2 = ((n : ℤ) - 1) % 2
    else x.delta2 true o C i = 0 := by
  split
  · next h =>
    have he := Int.even_iff.mp (x.unitary_congr o C i h)
    have hc := card_erase_add_one (show i ∈ x.singles by simp [singles, h])
    have := x.rank_singles
    omega
  · exact x.unitary_moved o C i ‹_›

end BMSZ.Counting.Symmetric.Marked
