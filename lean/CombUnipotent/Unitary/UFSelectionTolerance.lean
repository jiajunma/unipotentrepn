import CombUnipotent.Unitary.UFSelectionRatio
import CombUnipotent.Unitary.UFSelectionModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A common positive tolerance works for both bounds. -/
theorem rayleigh_joint_tolerance (C L t : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) (ht : 0 < t) (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ (2 * (1 + t * L)) * τ ≤ δ ∧ (2 * (1 + t * C + t)) * τ ≤ δ := by
  have hA : 0 < 2 * (1 + t * L) := by positivity
  have hB : 0 < 2 * (1 + t * C + t) := by positivity
  have hAr := rayleigh_joint_ratio (2 * (1 + t * L)) hA δ hδ
  have hBr := rayleigh_joint_ratio (2 * (1 + t * C + t)) hB δ hδ
  refine ⟨min (δ / (2 * (1 + t * L))) (δ / (2 * (1 + t * C + t))),
    lt_min hAr.1 hBr.1, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hA.le).trans hAr.2
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le).trans hBr.2

end BMSZ.Theory.Paper.JAMS
