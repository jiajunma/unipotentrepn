import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- The common exponential normalizes an individual term. -/
theorem ray_normalize (a b x : ι → ℝ) (t : ℝ) (l : ℂ) : ((Real.exp (-axisLog a b a t) : ℝ) : ℂ) * (l * ((Real.exp (axisLog a b x t) : ℝ) : ℂ)) = l * ((axisRatio a b x t : ℝ) : ℂ) := by
  have h : Real.exp (-axisLog a b a t) * Real.exp (axisLog a b x t) =
      axisRatio a b x t := by
    rw [axisRatio, ← Real.exp_add]
    congr 1
    ring
  rw [← h, Complex.ofReal_mul]
  ring

end BMSZ.Counting.Continuation.AV.Packet
