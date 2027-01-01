import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- Factor out the designated larger exponential before taking absolute values. -/
theorem ray_extract (s r : Bool) (u v : ℝ) :
    raySign s * Real.exp u - raySign r * Real.exp v =
      Real.exp u * (raySign s - raySign r * Real.exp (v - u)) := by
  have h : Real.exp u * Real.exp (v - u) = Real.exp v := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← h]
  ring

end BMSZ.Counting.Continuation.AV.Packet
