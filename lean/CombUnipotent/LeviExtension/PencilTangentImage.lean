import CombUnipotent.LeviExtension.PencilTangentVector
import CombUnipotent.LeviExtension.SignedPencilOrigin
import CombUnipotent.LeviExtension.CayleyPathDifference
import CombUnipotent.LeviExtension.SignedPencilValue

/-! # The tangent pencil specializes the Cayley path difference formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (d : E →ₗ[ℂ] End ℂ V) (a : Option α → TrivSqZeroExt ℂ ℂ)
    (T A : End ℂ V) (H : E → End ℂ V)

/-- The tangent pencil specializes the Cayley path difference formula. -/
theorem pencil_tangent_image (hx : local_point a) (ha : ∀ i, (a i).fst = 0) (ht : (a none).snd = 1) (hH : regular_vector e H) :
    variation e a (fun y ↦ conjugated (BMSZ.Orbit.Eigenflag.motion d y) (T + (e y none) • A + (e y none)^2 • H y) - T) (⁅d (affine_direction e a), T⁆ + A) := by
  have hN : variation e a (fun y ↦ T + (e y none) • A + (e y none)^2 • H y) A :=
    pencil_tangent_vector e a T A H hx ha ht hH
  have h := cayley_path_difference e d
    (fun y ↦ T + (e y none) • A + (e y none)^2 • H y) a A hx ha hN
  simpa only [signed_pencil_origin e T A H] using h

end BMSZ.Theory.LeviExtension.Effective
