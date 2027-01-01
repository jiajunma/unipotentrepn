import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayNormalize
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Normalize a finite exponential expansion. -/
theorem ray_rescale (a b : ι → ℝ) (u : Finset κ) (x : κ → ι → ℝ) (v : κ → ℝ → ℂ) (t : ℝ) (l : ℂ) : ((Real.exp (-axisLog a b a t) : ℝ) : ℂ) * (l * (∑ k ∈ u, v k t * ((Real.exp (axisLog a b (x k) t) : ℝ) : ℂ))) = l * (∑ k ∈ u, v k t * ((axisRatio a b (x k) t : ℝ) : ℂ)) := by
  rw [mul_left_comm, Finset.mul_sum]
  apply congrArg (fun z : ℂ ↦ l * z)
  apply Finset.sum_congr rfl
  intro k hk
  exact ray_normalize a b (x k) t (v k t)

end BMSZ.Counting.Continuation.AV.Packet
