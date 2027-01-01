import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- An overall complex factor in an exponential coefficient. -/
theorem ray_atom_factor (x : ι → ℝ) (c : ℂ) (v : ℂ) (u : ι → ℝ) :
    rayAtom x (c * v) u = v * rayAtom x c u := by
  simp only [rayAtom]
  ring

end BMSZ.Counting.Continuation.AV.Packet
