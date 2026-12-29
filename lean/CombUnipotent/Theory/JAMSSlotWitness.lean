import CombUnipotent.Theory.JAMSSlotLie
import CombUnipotent.Theory.JAMSSlotRepresentatives

/-! # Upper triangular witnesses on the original model -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem slot_witness {f : Family} {n : ℕ} (hc : classicalSize f n) {i j : Fin n} (h : (i,j) ∈
    classicalSlots f n)  :
    ∃ x : f.Lie n, x ∈ matrixUpper f n ∧ x.val i j ≠ 0 ∧ ∀ a b, x.val a b ≠ 0 → (a = i ∧ b = j)
      ∨ (a = j.rev ∧ b = i.rev) := by
  let x : f.Lie n := ⟨slotVector f i j, slotVector_mem hc i j⟩
  refine ⟨x, (upper_iff_entries x).mpr ?_, ?_, ?_⟩
  · exact slotVector_upper (f := f) (slot_bounds h).1
  · exact slotVector_nonzero hc h
  · intro a b hn
    exact slot_support (f := f) (i := i) (j := j) (a := a) (b := b) hn

end BMSZ.Theory.Paper.JAMS.Family
