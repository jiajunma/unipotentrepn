import CombUnipotent.Unitary.UFPeakBound
import CombUnipotent.Unitary.UFPeakEq
import CombUnipotent.Unitary.UFPeakFaithful
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every nonidentity element has peak strictly below one. -/
theorem unitaryPeak_strict [Fintype ι] [Nonempty ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (hD : Function.Injective D) (b : OrthonormalBasis ι ℂ V) (k : K) (hk : k ≠ 1) : unitaryPeak D b k < 1 := by
  have hle : unitaryPeak D b k ≤ 1 :=
    unitaryPeak_le_one D b (fun i => b.norm_eq_one i) k
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    apply hk
    apply unitaryPeak_basis_fixed D hD b k
    exact (unitaryPeak_eq_one D b (fun i => b.norm_eq_one i) k).mp heq

end BMSZ.Theory.Paper.JAMS
