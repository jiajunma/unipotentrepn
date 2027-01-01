import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Nonnegativity of the finite peak. -/
theorem unitaryPeak_nonneg [Fintype ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (k : K) :
    0 ≤ unitaryPeak D v k := by
  unfold unitaryPeak
  apply div_nonneg
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · positivity

end BMSZ.Theory.Paper.JAMS
