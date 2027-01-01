import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Translation by zero fixes the initial logarithms. -/
theorem ray_shift_zero (i : ι) (u : ι → ℝ) : rayShift i u 0 = u := by
  funext j
  simp only [rayShift, ite_self, add_zero]

end BMSZ.Counting.Continuation.AV.Packet
