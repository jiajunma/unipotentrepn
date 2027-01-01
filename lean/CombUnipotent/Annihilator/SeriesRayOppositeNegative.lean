import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRayCastHalf

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- A negative half-height cannot be a parameter of opposite residue. -/
theorem ray_opposite_negative (a : ℕ) (w : ℤ) (z : ℂ)
    (hz : 2 * z = (w : ℂ))
    (ho : Odd ((a : ℤ) - w)) :
    (((a : ℝ) / 2 : ℝ) : ℂ) ≠ -z := by
  intro h
  have h' : ((a : ℤ) : ℂ) = ((-w : ℤ) : ℂ) := by
    rw [Int.cast_natCast, ← ray_cast_half a, h, mul_neg, hz, Int.cast_neg]
  have h'' : (a : ℤ) = -w := by
    exact_mod_cast h'
  obtain ⟨r, hr⟩ := ho
  omega

end BMSZ.Counting.Continuation.AV.Packet
