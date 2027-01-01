import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUExists
import CombUnipotent.CountingProof.HOneUFull
import CombUnipotent.CountingProof.HOneUZero
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The right multiplicities are determined by the unique supporting cell. -/
theorem cellMultiplicity_formula [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] : ∃ i : W, ∀ o : W, cellMultiplicity d o X = if o ∈ regularCell d i then finrank ℂ V else 0 := by
  obtain ⟨i, hi⟩ := regularDiagonal_exists d X
  refine ⟨i, fun o => ?_⟩
  by_cases ho : o ∈ regularCell d i
  · rw [if_pos ho]
    exact cellMultiplicity_full d X i hi o ho
  · rw [if_neg ho]
    exact cellMultiplicity_outside d X i hi o ho

end BMSZ.Counting.Hecke
