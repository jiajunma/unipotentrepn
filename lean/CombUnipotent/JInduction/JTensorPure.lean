import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The actual tensor comparison is the rank one operator. -/
theorem biTensor_pure [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (z : Z) (l : Module.Dual ℂ U) (u : U) : biTensor S A (z ⊗ₜ[ℂ] l) u = l u • z := by rfl

end BMSZ.Counting.JInduction
