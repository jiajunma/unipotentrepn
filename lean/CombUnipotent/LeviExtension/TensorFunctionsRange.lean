import CombUnipotent.LeviExtension.TensorRegularImage
import CombUnipotent.LeviExtension.TensorRegularLift

/-! # The image of the tensor map is the entire subspace of regular functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The image of the tensor map is the entire subspace of regular functions. -/
theorem tensor_functions_range (A : Subalgebra ℂ (G → ℂ)) (U : Type)
    [AddCommGroup U] [Module ℂ U] :
    LinearMap.range (tensorFunctions A U) = (regular A U).restrictScalars ℂ := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨t, rfl⟩
    exact tensor_regular_image t
  · intro hy
    exact tensor_regular_lift hy

end BMSZ.Theory.LeviExtension.CompactBase
