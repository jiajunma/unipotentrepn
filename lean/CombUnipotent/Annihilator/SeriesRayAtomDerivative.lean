import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayShiftPairing
import CombUnipotent.Annihilator.SeriesRayWeightedDerivative

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Moving a coordinate multiplies the exponential by its frequency. -/
theorem ray_atom_derivative (i : ι) (x : ι → ℝ) (c : ℂ) (u : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun w ↦ rayAtom x c (rayShift i u w))
      (rayAtom x (c * (x i : ℂ)) (rayShift i u t)) t := by
  simp only [rayAtom, ray_shift_pairing]
  exact ray_weighted_derivative (rayPairing x u) (x i) c t

end BMSZ.Counting.Continuation.AV.Packet
