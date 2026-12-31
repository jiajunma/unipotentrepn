import CombUnipotent.LeviExtension.SignedPencilValue
import CombUnipotent.LeviExtension.SignedPencilOrigin
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The explicit pencil has tangent vector A at the given local point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (d : E →ₗ[ℂ] End ℂ V) (a : Option α → TrivSqZeroExt ℂ ℂ)
    (T A : End ℂ V) (H : E → End ℂ V)

/-- The explicit pencil has tangent vector A at the given local point. -/
theorem pencil_tangent_vector (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : End ℂ V)
    (H : E → End ℂ V) (hx : local_point a)
    (ha : ∀ i : Option α, (a i).fst = 0) (ht : (a none).snd = 1)
    (hH : regular_vector e H) :
    variation e a (fun y ↦ T + (e y none) • A + (e y none)^2 • H y) A := by
  have h := signed_pencil_value e a T A H hx ha hH
  rw [ht, one_smul] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
