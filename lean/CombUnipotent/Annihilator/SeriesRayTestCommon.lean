import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayTestSum
import CombUnipotent.Annihilator.SeriesRayAtomFactor

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- A common spectral multiplier can be taken outside the finite sum. -/
theorem ray_test_common
    (ls : List ℂ)
    (S : Finset κ)
    (x : κ → ι → ℝ)
    (c : κ → ℂ)
    (v : ℂ)
    (hv : ∀ j ∈ S, raySymbolProduct ls (x j) = v)
    (u : ι → ℝ) :
    rayTest ls (rayExpSum S x c) u = v * rayExpSum S x c u := by
  rw [ray_test_sum]
  simp only [rayExpSum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hv j hj, ray_atom_factor]

end BMSZ.Counting.Continuation.AV.Packet
