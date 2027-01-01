import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Squared norms of sum and difference of two unit vectors add to four. -/
theorem unitaryPeak_term (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
  rw [norm_add_sq (𝕜 := ℂ) x y, norm_sub_sq (𝕜 := ℂ) x y, hx, hy]
  ring

end BMSZ.Theory.Paper.JAMS
