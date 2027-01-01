import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayExtract
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The exact normalized numerator with both sign choices. -/
theorem ray_numerator (s r : Bool) (u v : ℝ) : abs (raySign s * Real.exp u - raySign r * Real.exp v) = Real.exp u * rayCorrection s r u v := by
  simp only [ray_extract, abs_mul, abs_of_pos (Real.exp_pos u), rayCorrection]

end BMSZ.Counting.Continuation.AV.Packet
