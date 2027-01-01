import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- A coordinate translate adds exactly its linear frequency. -/
theorem ray_shift_pairing (i : ι) (x : ι → ℝ) (u : ι → ℝ) (t : ℝ) : rayPairing x (rayShift i u t) = rayPairing x u + t * x i := by
  simp only [rayPairing, rayShift, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_comm (x i) t]

end BMSZ.Counting.Continuation.AV.Packet
