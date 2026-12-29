import CombUnipotent.Theory.JAMSSlotWeights
import CombUnipotent.Theory.JAMSMatrixRoots

/-! # Both directions between the actual positive system and the canonical pairs -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module BMSZ.Counting.Continuation.AV
open scoped Classical

theorem positive_of_slot {f : Family} {n : ℕ} (hc : classicalSize f n) {i j : Fin n} (hp : (i,j) ∈
    classicalSlots f n) :
    entryWeight f i j ∈ (matrixRoots f n).positive := by
  apply ((matrixRoots f n).complete _).mpr
  apply (positive_matrix_iff (f := f) (n := n) _).mpr
  refine ⟨entryWeight_ne_zero (slot_bounds hp).1.ne, ?_⟩
  obtain ⟨x, hxu, hxij, hx⟩ := slot_witness hc hp
  refine ⟨x, hxu, ?_, ?_⟩
  · intro h
    apply hxij
    rw [h]
    rfl
  · intro a b hab
    rcases hx a b hab with h | h
    · rcases h with ⟨rfl, rfl⟩
      rfl
    · rcases h with ⟨rfl, rfl⟩
      exact (entryWeight_reflected hc i j).symm

theorem slot_of_positive {f : Family} {n : ℕ} (hc : classicalSize f n) {α : Module.Dual ℂ
    (matrixDiagonal f n)} (hα : α ∈ (matrixRoots f n).positive) :
    ∃ p ∈ classicalSlots f n, entryWeight f p.1 p.2 = α := by
  classical
  have hpos : (matrixFlag f n).Positive α := ((matrixRoots f n).complete α).mp hα
  obtain ⟨hα0, x, hu, hx, he⟩ := (positive_matrix_iff (f := f) (n := n) α).mp hpos
  obtain ⟨i, j, h⟩ := matrix_nonzero_entry (x := x) hx
  have hw : entryWeight f i j ≠ 0 := by
    rw [← he i j h]
    exact hα0
  have hij : i < j := positive_entry_strict hu h hw
  rcases slot_of_entry hc x hij h with hslot | hslot
  · exact ⟨(i, j), hslot, (he i j h).symm⟩
  · exact ⟨(j.rev, i.rev), hslot, (entryWeight_reflected hc i j).trans (he i j h).symm⟩

end BMSZ.Theory.Paper.JAMS.Family
