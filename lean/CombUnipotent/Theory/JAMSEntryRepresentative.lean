import CombUnipotent.Theory.JAMSSlotRepresentatives

/-! # The canonical representative of a strict upper entry -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem slot_of_entry {f : Family} {n : ℕ} (hc : classicalSize f n) (x : f.Lie n) {i j : Fin n}
    (hij : i < j) (hn : x.val i j ≠ 0) :
    (i,j) ∈ classicalSlots f n ∨ (j.rev,i.rev) ∈ classicalSlots f n := by
  rcases lt_trichotomy j i.rev with h | h | h
  · left
    exact (mem_classicalSlots i j).mpr ⟨hij, Or.inl h⟩
  · rcases hc with hfo | ⟨hfs, hEven⟩
    · subst f
      subst j
      exact (hn (orthogonal_antidiag_zero x i)).elim
    · left
      exact (mem_classicalSlots i j).mpr ⟨hij, Or.inr ⟨hfs, h⟩⟩
  · right
    exact slot_of_later_entry hij h

end BMSZ.Theory.Paper.JAMS.Family
