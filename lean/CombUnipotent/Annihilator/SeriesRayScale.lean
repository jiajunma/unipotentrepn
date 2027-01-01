import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Scale a family of linear tests by the common normalizing exponential. -/
theorem ray_scale (a b : ι → ℝ) (T : τ → ℝ → V →ₗ[ℂ] ℂ) (z : τ) (t : ℝ) (v : V) : (((Real.exp (-axisLog a b a t) : ℝ) : ℂ) • T z t) v = ((Real.exp (-axisLog a b a t) : ℝ) : ℂ) * T z t v := by simp [smul_eq_mul]

end BMSZ.Counting.Continuation.AV.Packet
