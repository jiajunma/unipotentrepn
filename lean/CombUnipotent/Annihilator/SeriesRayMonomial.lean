import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- Power of an individual eigenvalue in a determinant term. -/
theorem ray_monomial (s : Fin n → Bool) (u : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) : (rayEigen s u (π i)) ^ i.val = raySign (s (π i)) ^ i.val * Real.exp ((i.val : ℝ) * u (π i)) := by
  unfold rayEigen
  rw [mul_pow, ← Real.exp_nat_mul]

end BMSZ.Counting.Continuation.AV.Packet
