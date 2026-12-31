import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # The tensor maps commute with the left inclusion on every tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (U : Submodule ℂ X) (D : S ⊗[ℂ] ↥U) (z : S)

/-- The tensor maps commute with the left inclusion on every tensor. -/
theorem formal_point_lift (u : S →ₐ[ℂ] R) :
    (u.toLinearMap.rTensor (↥U × ℂ)) ((LinearMap.inl ℂ ↥U ℂ).lTensor S D) =
      (LinearMap.inl ℂ ↥U ℂ).lTensor R ((u.toLinearMap.rTensor ↥U) D) := by
  induction D using TensorProduct.induction_on with
  | zero => simp
  | tmul s d => simp
  | add D₁ D₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]

end BMSZ.Theory.LeviExtension.Effective
