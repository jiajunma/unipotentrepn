import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Evaluation of a tensor after extension. -/
theorem biExtension_apply [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (q : V →ₗ[ℂ] U) (y : Z ⊗[ℂ] Module.Dual ℂ U) (x : V) : biExtension S A q y x = biTensor S A y (q x) := by
  rfl

end BMSZ.Counting.JInduction
