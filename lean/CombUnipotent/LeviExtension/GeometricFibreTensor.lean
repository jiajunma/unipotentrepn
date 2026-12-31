import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! # Apply the supplied nontriviality theorem with Ω before B -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- Apply the supplied nontriviality theorem with Ω before B. -/
theorem geometric_fibre_tensor {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω] [Algebra A B] [Algebra A Ω] [IsDomain B] (hx : Function.Injective (algebraMap A Ω)) (hf : Function.Injective (algebraMap A B)) : Nontrivial (Ω ⊗[A] B) := by
  exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A Ω B hx hf

end BMSZ.Theory.LeviExtension.Effective
