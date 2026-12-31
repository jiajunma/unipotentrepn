import CombUnipotent.LeviExtension.FormalPointLift
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # Apply tensor naturality and the two zero hypotheses to the expanded tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (U : Submodule ℂ X) (D : S ⊗[ℂ] ↥U) (z : S)

/-- Apply tensor naturality and the two zero hypotheses to the expanded tensor. -/
theorem formal_point_central (u : S →ₐ[ℂ] R) (hD : (u.toLinearMap.rTensor ↥U) D = 0) (hz : u z = 0) : (u.toLinearMap.rTensor (↥U × ℂ)) (((LinearMap.inl ℂ ↥U ℂ).lTensor S D) + (z ⊗ₜ[ℂ] ((0 : ↥U), (1 : ℂ)))) = 0 := by
  rw [map_add, formal_point_lift (U := U) (D := D) u, hD, map_zero, zero_add]
  simp [hz]

end BMSZ.Theory.LeviExtension.Effective
