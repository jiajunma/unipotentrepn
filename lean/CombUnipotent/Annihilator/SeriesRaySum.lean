import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayProduct
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Finite sums preserve precisely the maximal vectors. -/
theorem ray_sum
    (a b : ι → ℝ)
    (u : Finset κ)
    (x : κ → ι → ℝ)
    (v : κ → ℝ → ℂ)
    (w : κ → ℂ)
    (he : ∀ k ∈ u, (∑ i, (x k i) ^ 2) = (∑ i, (a i) ^ 2))
    (hv : ∀ k ∈ u, Tendsto (v k) atTop (𝓝 (w k))) :
    Tendsto (fun t ↦ (∑ k ∈ u, v k t * ((axisRatio a b (x k) t : ℝ) : ℂ))) atTop (𝓝 (∑ k ∈ (u.filter (fun k ↦ x k = a)), w k)) := by
  rw [Finset.sum_filter]
  exact tendsto_finsetSum u (fun k hk ↦
    ray_product a b (x k) (he k hk) (v k) (w k) (hv k hk))

end BMSZ.Counting.Continuation.AV.Packet
