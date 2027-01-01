import CombUnipotent.JInduction.JTensorEvaluate
import CombUnipotent.JInduction.JTensorPure
import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Rank one formula for extension by a projection. -/
theorem biExtension_pure [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (q : V →ₗ[ℂ] U) (z : Z) (l : Module.Dual ℂ U) (x : V) :
    biExtension S A q (z ⊗ₜ[ℂ] l) x = l (q x) • z := by
  rw [biExtension_apply, biTensor_pure]

end BMSZ.Counting.JInduction
