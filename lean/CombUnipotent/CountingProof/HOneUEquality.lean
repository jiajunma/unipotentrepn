import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUExists
import CombUnipotent.CountingProof.HOneUIff
import CombUnipotent.CountingProof.HOneUEqual
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The cell of any occurrence is precisely the full occurrence set. -/
theorem regularCell_of_occurrence [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (j : W) (hj : cellMultiplicity d j X ≠ 0) : regularCell d j = {o : W | cellMultiplicity d o X ≠ 0} := by
  obtain ⟨i, hi⟩ := regularDiagonal_exists d X
  have hji : j ∈ regularCell d i :=
    (cellMultiplicity_ne_iff d X i hi j).mp hj
  rw [regularCell_eq d hji]
  apply Set.ext
  intro o
  exact (cellMultiplicity_ne_iff d X i hi o).symm

end BMSZ.Counting.Hecke
