import CombUnipotent.LeviExtension.CharacterTensorExtend
import CombUnipotent.LeviExtension.PointLiftRetraction
import CombUnipotent.LeviExtension.PointLiftAgreement
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Lift the character along the split algebra map to a complex character on B -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]

/-- Lift the character along the split algebra map to a complex character on B. -/
theorem split_algebra_lift [IsAlgClosed Ω] [Algebra.FiniteType ℂ B] (i : A →ₐ[ℂ] B) (χ : A →ₐ[ℂ] Ω) (r : B →ₗ[ℂ] A) (hr : r 1 = 1) (hm : ∀ (a : A) (b : B), r (i a * b) = a * r b) : ∃ e : B →ₐ[ℂ] Ω, ∀ a : A, e (i a) = χ a := by
  letI : Algebra A B := i.toRingHom.toAlgebra
  letI : Algebra A Ω := χ.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A B :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap ℂ B c = i (algebraMap ℂ A c)
      exact (i.commutes c).symm
  letI : IsScalarTower ℂ A Ω :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap ℂ Ω c = χ (algebraMap ℂ A c)
      exact (χ.commutes c).symm
  have hretr : ∃ s : B →ₗ[A] Ω, s 1 = 1 :=
    point_lift_retraction i χ r hr hm
  obtain ⟨s, hs⟩ := hretr
  obtain ⟨ψ⟩ := character_tensor_extend s hs
  refine ⟨ψ.restrictScalars ℂ, fun a => ?_⟩
  exact ψ.commutes a

end BMSZ.Theory.LeviExtension.Effective
