import CombUnipotent.Unitary.UFPeakEq
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The peak takes value one at the group identity. -/
theorem unitaryPeak_one [Fintype ι] [Nonempty ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (hv : ∀ i, ‖v i‖ = 1) : unitaryPeak D v 1 = 1 := by
  apply (unitaryPeak_eq_one D v hv 1).2
  intro i
  have hD : D 1 = (1 : V ≃ₗᵢ[ℂ] V) := map_one D
  exact congrArg (fun e : V ≃ₗᵢ[ℂ] V => e (v i)) hD

end BMSZ.Theory.Paper.JAMS
