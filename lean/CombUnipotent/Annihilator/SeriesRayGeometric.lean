import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBit
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The denominator is the exponential of the half sum. -/
theorem ray_geometric (s r : Bool) (u v : ℝ) :
    Real.sqrt |(raySign s * Real.exp u) * (raySign r * Real.exp v)| =
      Real.exp ((u + v) / 2) := by
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _)).mpr
  rw [← Real.exp_add]
  have h_exp : (u + v) / 2 + (u + v) / 2 = u + v := by ring
  rw [h_exp]
  have h_abs :
      |(raySign s * Real.exp u) * (raySign r * Real.exp v)| =
        Real.exp u * Real.exp v := by
    simp only [abs_mul, ray_bit, abs_of_pos (Real.exp_pos u),
      abs_of_pos (Real.exp_pos v), one_mul]
  rw [h_abs, Real.exp_add]

end BMSZ.Counting.Continuation.AV.Packet
