import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUExists
import CombUnipotent.CountingProof.HOneUIff
import CombUnipotent.CountingProof.HOneUFull
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- An irreducible right type occurs on exactly one double cell as a set. -/
theorem unique_right_cell [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] : ∃! C : Set W, (∃ i : W, C = regularCell d i) ∧ (∀ o : W, cellMultiplicity d o X ≠ 0 ↔ o ∈ C) ∧ (∀ o ∈ C, cellMultiplicity d o X = finrank ℂ V) := by
  obtain ⟨i, hi⟩ := regularDiagonal_exists d X
  refine ⟨regularCell d i, ⟨⟨i, rfl⟩, fun o => cellMultiplicity_ne_iff d X i hi o,
    fun o ho => cellMultiplicity_full d X i hi o ho⟩, ?_⟩
  intro C hC
  apply Set.ext
  intro o
  exact (hC.2.1 o).symm.trans (cellMultiplicity_ne_iff d X i hi o)

end BMSZ.Counting.Hecke
