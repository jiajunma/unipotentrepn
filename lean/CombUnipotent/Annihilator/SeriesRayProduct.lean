import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayCast
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- A convergent coefficient can be selected at the leading exponent. -/
theorem ray_product (a b x : ι → ℝ)
    (he : (∑ i, (x i) ^ 2) = (∑ i, (a i) ^ 2))
    (v : ℝ → ℂ) (l : ℂ)
    (hv : Tendsto v atTop (𝓝 l)) :
    Tendsto (fun t ↦ v t * ((axisRatio a b x t : ℝ) : ℂ)) atTop
      (𝓝 (if x = a then l else 0)) := by
  have h := hv.mul (ray_cast a b x he)
  by_cases hxa : x = a
  · simpa [hxa] using h
  · simpa [hxa] using h

end BMSZ.Counting.Continuation.AV.Packet
