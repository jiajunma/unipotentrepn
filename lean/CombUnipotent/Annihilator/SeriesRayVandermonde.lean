import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayStrictProduct
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- Determinant of the actual real eigenvalues. -/
theorem ray_vandermonde (s : Fin n → Bool) (u : Fin n → ℝ) :
    (Matrix.vandermonde (rayEigen s u)).det =
      ∏ p ∈ rayPairs n, (rayEigen s u p.2 - rayEigen s u p.1) := by
  rw [Matrix.det_vandermonde]
  exact (ray_strict_product (n := n) (fun p : Fin n × Fin n ↦ rayEigen s u p.2 - rayEigen s u p.1)).symm

end BMSZ.Counting.Continuation.AV.Packet
