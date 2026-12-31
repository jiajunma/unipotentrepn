import CombUnipotent.LeviExtension.PencilTangentLocal
import CombUnipotent.LeviExtension.PencilTangentOrigin
import CombUnipotent.LeviExtension.PencilTangentValue
import CombUnipotent.LeviExtension.PencilTangentImage
import CombUnipotent.LeviExtension.PencilTangentEntry

/-! # Read the first derivative of a corrected pencil up to a commutator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (d : E →ₗ[ℂ] End ℂ V)
    (T A : End ℂ V) (H : E → End ℂ V)
    (u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)
    (D : MvPowerSeries Unit ℂ ⊗[ℂ] End ℂ V)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Read the first derivative of a corrected pencil up to a commutator. -/
theorem pencil_tangent_path
    (hu : ∀ f, (u f).fst = origin Unit ℂ f) (h1 : (u (MvPowerSeries.X ())).snd = 1)
    (hq : q (MvPowerSeries.X none) = MvPowerSeries.X ())
    (h0 : (origin Unit ℂ).comp q = origin (Option α) ℂ) (hH : regular_vector e H)
    (hD : ∀ l : Dual ℂ (End ℂ V), rational_value e (fun i ↦ q (MvPowerSeries.X i))
      (fun y ↦ l (conjugated (BMSZ.Orbit.Eigenflag.motion d y)
        (T + (e y none) • A + (e y none)^2 • H y) - T)) (read l D)) :
    ∃ v : E, ∀ l : Dual ℂ (End ℂ V),
      (u (read l D)).snd = l (⁅d v,T⁆ + A) := by
  let a := fun i : Option α ↦ u (q (MvPowerSeries.X i))
  have hx : local_point a := pencil_tangent_local u q
  have ha : ∀ i, (a i).fst = 0 := pencil_tangent_origin u q hu h0
  have ht : (a none).snd = 1 := pencil_tangent_value u q h1 hq
  have hvar := pencil_tangent_image e d a T A H hx ha ht hH
  refine ⟨affine_direction e a, ?_⟩
  exact pencil_tangent_entry e _ q D u _ hD hvar

end BMSZ.Theory.LeviExtension.Effective
