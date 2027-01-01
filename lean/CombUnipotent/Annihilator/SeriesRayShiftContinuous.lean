import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- A change of one logarithm gives a continuous line. -/
theorem ray_shift_continuous (i : ι) (u : ι → ℝ) : Continuous (rayShift i u) := by
  apply continuous_pi
  intro j
  by_cases hij : i = j
  · simp only [rayShift, if_pos hij]
    fun_prop
  · simp only [rayShift, if_neg hij]
    fun_prop

end BMSZ.Counting.Continuation.AV.Packet
