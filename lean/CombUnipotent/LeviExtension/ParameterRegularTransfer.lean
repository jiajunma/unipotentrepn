import CombUnipotent.LeviExtension.ParameterRegularInjective
import CombUnipotent.LeviExtension.ParameterRegularTensor
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! # Flatness transfers injectivity of multiplication by a to the tensor product -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Flatness transfers injectivity of multiplication by a to the tensor product. -/
theorem parameter_regular_transfer [Algebra A B] [Module.Flat A B] (ha : ∀ x : M, a • x = 0 → x = 0) : ∀ x : B ⊗[A] M, algebraMap A B a • x = 0 → x = 0 := by
  have hf : Function.Injective (LinearMap.lsmul A M a) :=
    parameter_regular_injective ha
  have hf' : Function.Injective ((LinearMap.lsmul A M a).lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := B)
      (LinearMap.lsmul A M a) hf
  intro x hx
  apply hf'
  rw [parameter_regular_tensor x, hx, map_zero]

end BMSZ.Theory.LeviExtension.Effective
