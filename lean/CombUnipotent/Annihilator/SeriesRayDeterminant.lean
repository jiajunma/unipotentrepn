import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPermutationProduct
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- Termwise expansion of the Vandermonde determinant. -/
theorem ray_determinant
    (s : Fin n → Bool) (u : Fin n → ℝ) :
    (Matrix.vandermonde (rayEigen s u)).det = ∑ π : Equiv.Perm (Fin n), rayWeight s π * Real.exp (rayPowerLog u π) := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl ?_
  intro π _
  exact ray_permutation_product s u π

end BMSZ.Counting.Continuation.AV.Packet
