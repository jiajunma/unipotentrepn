import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySum
import CombUnipotent.Annihilator.SeriesRayRescale
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Extract the leading terms from an expansion valid deep in the chamber. -/
theorem ray_deep
    (a b : ι → ℝ)
    (u : Finset κ)
    (x : κ → ι → ℝ)
    (v : κ → ℝ → ℂ)
    (w : κ → ℂ)
    (he : ∀ k ∈ u, (∑ i, (x k i) ^ 2) = (∑ i, (a i) ^ 2))
    (hv : ∀ k ∈ u, Tendsto (v k) atTop (𝓝 (w k)))
    (l : ℂ)
    (f : ℝ → ℂ)
    (h : ∀ᶠ t in atTop, f t = l * (∑ k ∈ u, v k t * ((Real.exp (axisLog a b (x k) t) : ℝ) : ℂ))) :
    Tendsto (fun t ↦ ((Real.exp (-axisLog a b a t) : ℝ) : ℂ) * f t) atTop (𝓝 (l * (∑ k ∈ (u.filter (fun k ↦ x k = a)), w k))) := by
  refine ((ray_sum a b u x v w he hv).const_mul l).congr' ?_
  filter_upwards [h] with t ht
  rw [ht]
  exact (ray_rescale a b u x v t l).symm

end BMSZ.Counting.Continuation.AV.Packet
