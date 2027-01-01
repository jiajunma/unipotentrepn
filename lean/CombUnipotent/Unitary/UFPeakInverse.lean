import CombUnipotent.Unitary.UFPeakInvTerm
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Inversion preserves the peak. -/
theorem unitaryPeak_inv [Fintype ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (k : K) :
    unitaryPeak D v k⁻¹ = unitaryPeak D v k := by
  simp only [unitaryPeak, unitaryPeak_inverse_norm]

end BMSZ.Theory.Paper.JAMS
