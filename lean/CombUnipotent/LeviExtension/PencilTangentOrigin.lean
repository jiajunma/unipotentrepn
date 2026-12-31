import CombUnipotent.LeviExtension.CayleyPathZero
import CombUnipotent.LeviExtension.CayleyPathPoint

/-! # The tangent coordinates lie over the origin -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The tangent coordinates lie over the origin. -/
theorem pencil_tangent_origin
    (hu : ∀ f, (u f).fst = origin Unit ℂ f)
    (h0 : (origin Unit ℂ).comp q = origin (Option α) ℂ) :
    ∀ i : Option α, (u (q (MvPowerSeries.X i))).fst = 0 := by
  intro i
  rw [hu (q (MvPowerSeries.X i))]
  have h0i := DFunLike.congr_fun h0 (MvPowerSeries.X i)
  change origin Unit ℂ (q (MvPowerSeries.X i)) = origin (Option α) ℂ (MvPowerSeries.X i) at h0i
  rw [h0i]
  simp [origin]

end BMSZ.Theory.LeviExtension.Effective
