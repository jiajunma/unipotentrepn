import CombUnipotent.LeviExtension.GeometricFibreTensor
import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! # A rational point on the tensor fibre restricts to an A-algebra character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- A rational point on the tensor fibre restricts to an A-algebra character. -/
theorem geometric_fibre_character [Algebra A B] [Algebra A Ω] [IsScalarTower ℂ A B] [IsDomain B] [Algebra.FiniteType ℂ B] [IsAlgClosed Ω] (hx : Function.Injective (algebraMap A Ω)) (hf : Function.Injective (algebraMap A B)) : Nonempty (B →ₐ[A] Ω) := by
  let D := Ω ⊗[A] B
  letI : Nontrivial D :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A Ω B hx hf
  letI : Algebra.FiniteType Ω D := character_tensor_finite
  obtain ⟨ψ⟩ := fibre_rational_point (Ω := Ω) (B := D)
  exact character_tensor_restriction ψ

end BMSZ.Theory.LeviExtension.Effective
