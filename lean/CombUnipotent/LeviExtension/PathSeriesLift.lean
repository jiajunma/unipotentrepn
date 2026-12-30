import CombUnipotent.LeviExtension.PathSeriesSection
import CombUnipotent.LeviExtension.TransverseSeriesConstant
import CombUnipotent.Orbit.Eigenflag.OrbitSeriesSection

/-! # Lift the one-variable series identity through the field inclusion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open MvPowerSeries

variable (α : Type) [Finite α] {B : Type} [CommRing B] [Algebra ℂ B]
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] B)
    (p : B →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Lift the one-variable series identity through the field inclusion. -/
theorem path_series_lift (ht : p (g (X none)) = X ()) (hw : ∀ i : α, p (g (X (some i))) = 0) :
    ∀ r : MvPowerSeries (Option α) ℂ,
      ((algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp p.toRingHom) (g r) =
        transverse_series α r := by
  intro r
  have hr := DFunLike.congr_fun (path_series_section α g p ht hw) r
  have h := congrArg (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))) hr
  simpa [transverse_series] using h

end BMSZ.Theory.LeviExtension.Effective
