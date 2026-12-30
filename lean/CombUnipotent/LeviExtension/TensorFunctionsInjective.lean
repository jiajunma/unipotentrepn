import CombUnipotent.LeviExtension.TensorFunctionsCoefficients

/-! # Evaluation of regular tensors as vector functions is injective in every dimension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluation of regular tensors as vector functions is injective in every dimension. -/
theorem tensor_functions_injective (A : Subalgebra ℂ (G → ℂ)) (U : Type)
    [AddCommGroup U] [Module ℂ U] : Function.Injective (tensorFunctions A U) := by
  classical
  intro x y h
  let b := Module.Basis.ofVectorSpace ℂ U
  apply (TensorProduct.equivFinsuppOfBasisRight (M := ↥A) b).injective
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  funext g
  rw [tensor_functions_coefficients b x i g,
    tensor_functions_coefficients b y i g]
  rw [h]

end BMSZ.Theory.LeviExtension.CompactBase
