import CombUnipotent.Unitary.UFPeakNorm
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The sum of both square sums. -/
theorem unitaryPeak_sum [Fintype ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (hv : ∀ i, ‖v i‖ = 1) (k : K) :
    (∑ i : ι, ‖v i + D k (v i)‖ ^ 2) + (∑ i : ι, ‖v i - D k (v i)‖ ^ 2) = (4 * (Fintype.card ι : ℝ)) := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : ι, (4 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact unitaryPeak_term (v i) (D k (v i)) (hv i)
        (by rw [(D k).norm_map, hv i])
    _ = _ := by simp [mul_comm]

end BMSZ.Theory.Paper.JAMS
