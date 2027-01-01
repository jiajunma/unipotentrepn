import CombUnipotent.Unitary.UFPeakSumReal
import CombUnipotent.Unitary.UFPeakTrace
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Normalized real trace of the full action. -/
theorem unitaryPeak_trace [Fintype ι] [Nonempty ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis ι ℂ V) (k : K) : unitaryPeak D b k = 1/2 + (LinearMap.trace ℂ V (D k).toLinearEquiv.toLinearMap).re / (2 * (Fintype.card ι : ℝ)) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have htr :
      (LinearMap.trace ℂ V (D k).toLinearEquiv.toLinearMap).re =
        ∑ i : ι, (inner ℂ (b i) (D k (b i))).re := by
    exact unitaryPeak_trace_re ((D k).toLinearEquiv.toLinearMap) b
  unfold unitaryPeak
  rw [unitaryPeak_sum_re D b b.norm_eq_one k, htr]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := hcard.ne'
  field_simp [hn] <;> ring

end BMSZ.Theory.Paper.JAMS
