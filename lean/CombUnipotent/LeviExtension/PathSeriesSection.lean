import CombUnipotent.LeviExtension.PathSeriesCoordinate
import CombUnipotent.LeviExtension.TransverseSeriesConstant
import CombUnipotent.Orbit.Eigenflag.OrbitSeriesSection

/-! # Coordinate agreement implies the centred substitution equality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open MvPowerSeries

variable (α : Type) [Finite α] {B : Type} [CommRing B] [Algebra ℂ B]
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] B)
    (p : B →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Coordinate agreement implies the centred substitution equality. -/
theorem path_series_section (ht : p (g (X none)) = X ()) (hw : ∀ i : α, p (g (X (some i))) = 0) : p.comp g = centered_subst (fun i : Option α ↦ i.elim (X () : MvPowerSeries Unit ℂ) (fun _ ↦ 0)) (fun i ↦ match i with | none => constantCoeff_X () | some _ => map_zero _) := by
  have : IsAdicComplete (RingHom.ker (origin Unit ℂ).toRingHom) (MvPowerSeries Unit ℂ) := origin_complete
  apply series_agreement (origin Unit ℂ)
  intro j
  rw [centered_subst_X]
  first
  | exact path_series_coordinate (α := α) (g := g) (p := p) ht hw j
  | exact path_series_coordinate (α := α) (g := g) (p := p) (transverse_series_values α).1 ht hw j
  | exact path_series_coordinate (α := α) (g := g) (p := p) ht (transverse_series_values α).1 hw j
  | exact path_series_coordinate (α := α) (g := g) (p := p) ht hw (transverse_series_values α).1 j

end BMSZ.Theory.LeviExtension.Effective
