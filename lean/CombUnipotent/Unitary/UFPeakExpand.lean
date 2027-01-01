import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Expansion of the sum of squared norms of sums of two families. -/
theorem sum_sq_norm_of_add [Fintype ι] (x y : ι → V) :
    (∑ i : ι, ‖x i + y i‖ ^ 2) = (∑ i : ι, ‖x i‖ ^ 2) + 2 * (∑ i : ι, (inner ℂ (x i) (y i)).re) + (∑ i : ι, ‖y i‖ ^ 2) := by
  calc
    (∑ i : ι, ‖x i + y i‖ ^ 2) =
        ∑ i : ι, (‖x i‖ ^ 2 + 2 * (inner ℂ (x i) (y i)).re + ‖y i‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact norm_add_sq (𝕜 := ℂ) (x i) (y i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

end BMSZ.Theory.Paper.JAMS
