import CombUnipotent.Theory.JAMSReflectedRows

/-! # The sum over the canonical pairs on every reflected diagonal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Finset

theorem reflected_slot_sum {f : Family} {n : ℕ} (hc : classicalSize f n) (d : Fin n → ℂ) (hd : ∀ j
    : Fin n, d j.rev = -d j)  :
    (∑ p ∈ classicalSlots f n, (d p.1 - d p.2)) = ∑ i : Fin n, if i.val < n / 2 then (f.twiceRho
      n i.val : ℂ) * d i else 0 := by
  rw [classicalSlots_sum (f := f) d]
  apply Finset.sum_congr rfl
  intro i hi
  exact classical_row_sum hc d hd i

end BMSZ.Theory.Paper.JAMS.Family
