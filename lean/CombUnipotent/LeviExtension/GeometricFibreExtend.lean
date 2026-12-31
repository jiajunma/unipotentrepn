import CombUnipotent.LeviExtension.GeometricFibreAlgebra
import CombUnipotent.LeviExtension.GeometricFibreCharacter
import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! # Extend the character through a nontrivial tensor fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- Extend the character through a nontrivial tensor fibre. -/
theorem geometric_fibre_extend [IsDomain B] [Algebra.FiniteType ℂ B] [IsAlgClosed Ω] (hf : Function.Injective f) (hx : Function.Injective x) : ∃ w : B →ₐ[ℂ] Ω, ∀ a : A, w (f a) = x a := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : Algebra A Ω := x.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A B := geometric_fibre_algebra f
  letI : IsScalarTower ℂ A Ω := geometric_fibre_algebra x
  letI : Algebra.FiniteType Ω (Ω ⊗[A] B) := character_tensor_finite
  letI : Nontrivial (Ω ⊗[A] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A Ω B hx hf
  obtain ⟨ψ⟩ := fibre_rational_point (Ω := Ω) (B := Ω ⊗[A] B)
  obtain ⟨g⟩ := character_tensor_restriction ψ
  refine ⟨g.restrictScalars ℂ, ?_⟩
  intro a
  exact g.commutes a

end BMSZ.Theory.LeviExtension.Effective
