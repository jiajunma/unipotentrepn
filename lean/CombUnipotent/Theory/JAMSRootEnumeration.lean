import CombUnipotent.Theory.JAMSPositiveCoordinates

/-! # Enumeration of all positive weights on the original classical flag -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module BMSZ.Counting.Continuation.AV
open scoped Classical

theorem positive_eq_slots {f : Family} {n : ℕ} (hc : classicalSize f n) :
    (matrixRoots f n).positive = (classicalSlots f n).image (fun p : Fin n × Fin n ↦ entryWeight
      f p.1 p.2) := by
  classical
  apply Finset.ext
  intro α
  constructor
  · intro hα
    obtain ⟨p, hp, heq⟩ := slot_of_positive hc hα
    exact Finset.mem_image.mpr ⟨p, hp, heq⟩
  · intro hα
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hα
    exact positive_of_slot hc hp

end BMSZ.Theory.Paper.JAMS.Family
