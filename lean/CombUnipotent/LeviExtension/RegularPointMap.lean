import CombUnipotent.LeviExtension.TensorFunctionsInjective

/-! # Evaluation of regular vector functions at a character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Extend evaluation linearly off regular functions using a retraction.
The value on every regular function is independent of this choice. -/
def regularPointMap (χ : A →ₐ[ℂ] Ω) (U : Type) [AddCommGroup U] [Module ℂ U] :
    (G → U) →ₗ[ℂ] (Ω ⊗[ℂ] U) :=
  letI : AddCommGroup (A ⊗[ℂ] U) := TensorProduct.addCommGroup
  let p := (tensorFunctions A U).leftInverse
  (χ.toLinearMap.rTensor U).comp p

end BMSZ.Theory.LeviExtension.CompactBase
