import CombUnipotent.LeviExtension.PencilSeriesMap
import CombUnipotent.Orbit.Eigenflag.PencilHull

/-! # Vector regularity pulls back along the time coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPolynomial BMSZ.Orbit.Eigenflag

variable {E α : Type} [AddCommGroup E] [Module ℂ E] [Finite α]
    (e : E ≃ₗ[ℂ] (Option α → ℂ))
    {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Vector regularity pulls back along the time coordinate. -/
theorem pencil_series_vector (H : ℂ → V) (hH : regular_vector (LinearEquiv.funUnique Unit ℂ ℂ).symm H) : regular_vector e (fun y ↦ H (e y none)) := by
  intro l
  exact pencil_series_map e _ (hH l)

end BMSZ.Theory.LeviExtension.Effective
