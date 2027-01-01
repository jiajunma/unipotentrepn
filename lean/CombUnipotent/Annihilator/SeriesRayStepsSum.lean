import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayStepSum
import CombUnipotent.Annihilator.SeriesRayEigenNil
import CombUnipotent.Annihilator.SeriesRayEigenCons

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Iterate the coordinate factors without losing multiplicity. -/
theorem ray_steps_sum
    (ps : List (ι × ℂ))
    (S : Finset κ)
    (x : κ → ι → ℝ)
    (c : κ → ℂ) :
    raySteps ps (rayExpSum S x c) = rayExpSum S x (fun j ↦ c j * rayEigenvalue ps (x j)) := by
  induction ps with
  | nil =>
      change rayExpSum S x c = _
      simp only [ray_eigen_nil, mul_one]
  | cons p ps ih =>
      change rayStep p (raySteps ps (rayExpSum S x c)) = _
      rw [ih, ray_step_sum]
      apply congrArg (rayExpSum S x)
      funext j
      rw [ray_eigen_cons]
      ring

end BMSZ.Counting.Continuation.AV.Packet
