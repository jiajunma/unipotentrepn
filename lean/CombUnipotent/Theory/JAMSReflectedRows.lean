import CombUnipotent.Theory.JAMSClassicalCoefficients

/-! # The two contributions to the row coefficient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Finset

theorem classical_row_sum {f : Family} {n : ℕ} (hc : classicalSize f n) (d : Fin n → ℂ) (hd : ∀ j :
    Fin n, d j.rev = -d j) (i : Fin n) :
    (∑ j ∈ classicalColumns f i, (d i - d j)) = if i.val < n / 2 then (f.twiceRho n i.val : ℂ) *
      d i else 0 := by
  by_cases hi : i.val < n / 2
  · rw [if_pos hi, classical_columns_sum d hd i hi, sum_open_row d hd i hi,
      twiceRho_classical hc i]
    by_cases hs : f = .symplectic
    · rw [if_pos hs, if_pos hs]
      ring
    · rw [if_neg hs, if_neg hs]
      ring
  · rw [if_neg hi, empty_classical_columns (f := f) i hi, sum_empty]

theorem slot_difference_rev (d : Fin n → ℂ) (hd : ∀ j : Fin n, d j.rev = -d j) (i j : Fin n) :
    d j.rev - d i.rev = d i - d j := by rw [hd j, hd i]; ring

end BMSZ.Theory.Paper.JAMS.Family
