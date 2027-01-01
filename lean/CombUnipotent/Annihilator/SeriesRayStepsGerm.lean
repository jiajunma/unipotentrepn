import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayStepGerm

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Every finite product of factors preserves equality of germs. -/
theorem ray_steps_germ (ps : List (ι × ℂ)) (F G : (ι → ℝ) → ℂ) (u : ι → ℝ) (h : F =ᶠ[𝓝 u] G) : raySteps ps F =ᶠ[𝓝 u] raySteps ps G := by
  induction ps with
  | nil =>
      exact h
  | cons p ps ih =>
      change rayStep p (raySteps ps F) =ᶠ[𝓝 u] rayStep p (raySteps ps G)
      exact ray_step_germ p (raySteps ps F) (raySteps ps G) u ih

end BMSZ.Counting.Continuation.AV.Packet
