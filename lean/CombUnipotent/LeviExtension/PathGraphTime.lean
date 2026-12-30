import CombUnipotent.LeviExtension.PathSeriesLift
import CombUnipotent.LeviExtension.TransverseSeriesConstant
import CombUnipotent.Orbit.Eigenflag.OrbitSeriesSection

/-! # The none variable has nonzero transverse series value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open MvPowerSeries

variable (α : Type) [Finite α] {B : Type} [CommRing B] [Algebra ℂ B]
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] B)
    (p : B →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The none variable has nonzero transverse series value. -/
theorem path_graph_time (ht : p (g (X none)) = (X () : MvPowerSeries Unit ℂ)) (hw : ∀ i : α, p (g (X (some i))) = (0 : MvPowerSeries Unit ℂ)) : ((algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp p.toRingHom) (g (X none)) ≠ (0 : FractionRing (MvPowerSeries Unit ℂ)) := by
  rw [path_series_lift α g p ht hw (X none)]
  exact (transverse_series_values α).1

end BMSZ.Theory.LeviExtension.Effective
