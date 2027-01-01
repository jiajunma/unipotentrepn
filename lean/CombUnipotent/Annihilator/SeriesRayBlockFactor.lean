import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayFactor
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The block factors into a single exponential and its exact correction. -/
theorem ray_block_factor
    (s : Fin n → Bool)
    (u : Fin n → ℝ) :
    rayBlock s u = Real.exp (rayBlockLog u) * rayRest s u := by
  unfold rayBlock rayBlockLog rayRest
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  exact ray_factor (s p.1) (s p.2) (u p.1) (u p.2)

end BMSZ.Counting.Continuation.AV.Packet
