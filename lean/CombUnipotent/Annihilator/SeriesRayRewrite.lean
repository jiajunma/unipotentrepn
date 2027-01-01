import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPathProduct
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The tested block contribution is the factored summand. -/
theorem ray_rewrite (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (s : ι → Bool)
    (a b : ι → ℝ)
    (c : ℂ) (A : Finset ι)
    (t : ℝ) :
    (c * cubeWord A s) * ((rayFactors k e δ s (axisPath a b t) : ℝ) : ℂ) =
      ((c * cubeWord A s) * ((rayRemainder k e δ s (axisPath a b t) : ℝ) : ℂ)) *
        ((Real.exp (axisLog a b (rayExponent k e δ) t) : ℝ) : ℂ) := by
  rw [ray_path_product k e δ s a b t, Complex.ofReal_mul, ← mul_assoc]

end BMSZ.Counting.Continuation.AV.Packet
