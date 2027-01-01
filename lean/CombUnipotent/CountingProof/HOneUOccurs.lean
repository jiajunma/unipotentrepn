import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUExists
import CombUnipotent.CountingProof.HOneUIff
import CombUnipotent.CountingProof.HOneUReflexive
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Every irreducible right type occurs in a regular component. -/
theorem cellMultiplicity_exists [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] : ∃ i : W, cellMultiplicity d i X ≠ 0 := by
  obtain ⟨i, hi⟩ := regularDiagonal_exists d X
  exact ⟨i, (cellMultiplicity_ne_iff d X i hi i).mpr (regularCell_self d i)⟩

end BMSZ.Counting.Hecke
