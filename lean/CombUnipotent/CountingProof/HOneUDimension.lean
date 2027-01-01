import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- An irreducible representation has positive dimension. -/
theorem irreducible_dimension_pos [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) [X.IsIrreducible] :
    0 < finrank ℂ V := by
  letI : Nontrivial X.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ W) X.asModule
  letI : Nontrivial V := X.asModuleEquiv.injective.nontrivial
  exact Module.finrank_pos

end BMSZ.Counting.Hecke
