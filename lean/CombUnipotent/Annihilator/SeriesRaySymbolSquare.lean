import CombUnipotent.Annihilator.SeriesRayMultiplier

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- An even symbol depends only on the square of its input. -/
theorem ray_symbol_square (ls : List ℂ) (x y : ℝ) (h : x ^ 2 = y ^ 2) : raySymbol ls x = raySymbol ls y := by
  have hxy : (x : ℂ) ^ 2 = (y : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, h]
  simp only [raySymbol, hxy]

end BMSZ.Counting.Continuation.AV.Packet
