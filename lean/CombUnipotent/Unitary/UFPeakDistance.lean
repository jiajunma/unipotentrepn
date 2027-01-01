import CombUnipotent.Unitary.UFPeakIdentity
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The defect is the normalized squared displacement. -/
theorem unitaryPeak_displacement [Fintype ι] [Nonempty ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (hv : ∀ i, ‖v i‖ = 1) (k : K) : (4 * (Fintype.card ι : ℝ)) * (1 - unitaryPeak D v k) = (∑ i : ι, ‖v i - D k (v i)‖ ^ 2) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hden : 0 < 4 * (Fintype.card ι : ℝ) := mul_pos (by norm_num) hcard
  have hne : 4 * (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hden
  have hsum := unitaryPeak_sum D v hv k
  rw [unitaryPeak, mul_sub, mul_one]
  have hcancel :
      (4 * (Fintype.card ι : ℝ)) *
          ((∑ i : ι, ‖v i + D k (v i)‖ ^ 2) / (4 * (Fintype.card ι : ℝ))) =
        ∑ i : ι, ‖v i + D k (v i)‖ ^ 2 := by
    field_simp
  rw [hcancel]
  linarith

end BMSZ.Theory.Paper.JAMS
