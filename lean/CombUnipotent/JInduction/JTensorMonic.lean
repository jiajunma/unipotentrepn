import CombUnipotent.JInduction.JMatrixMonic
import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Extension along a split projection embeds the full tensor space. -/
theorem biExtension_injective [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (q : V →ₗ[ℂ] U) (f : U →ₗ[ℂ] V) (hf : q.comp f = LinearMap.id) : Function.Injective (biExtension S A q) := by
  intro x y hxy
  apply (biTensor S A).toLinearEquiv.injective
  apply matrix_extension_injective q f hf
  exact hxy

end BMSZ.Counting.JInduction
