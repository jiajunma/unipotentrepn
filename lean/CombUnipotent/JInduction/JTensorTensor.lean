import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The tensor comparison intertwines the entire product group. -/
theorem biTensor_equivariant [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (d : G × H) (y : Z ⊗[ℂ] Module.Dual ℂ U) :
    biTensor S A (Wreath.outer S A.dual d y) = biOperators S A d (biTensor S A y) := by
  exact IntertwiningMap.isIntertwining (Wreath.outer S A.dual) (biOperators S A)
    (biTensor S A).toIntertwiningMap d y

end BMSZ.Counting.JInduction
