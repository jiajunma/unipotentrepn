import CombUnipotent.Unitary.UFPeakDistance
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The peak is bounded above by one. -/
theorem unitaryPeak_le_one [Fintype ι] [Nonempty ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (hv : ∀ i, ‖v i‖ = 1) (k : K) :
    unitaryPeak D v k ≤ 1 := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hpos : (0 : ℝ) < 4 * (Fintype.card ι : ℝ) := by linarith
  have hsum : 0 ≤ ∑ i : ι, ‖v i - D k (v i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := unitaryPeak_displacement D v hv k
  have hprod : 0 ≤ (4 * (Fintype.card ι : ℝ)) * (1 - unitaryPeak D v k) := by
    rw [h]
    exact hsum
  nlinarith

end BMSZ.Theory.Paper.JAMS
