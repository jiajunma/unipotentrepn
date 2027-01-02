import CombUnipotent.Unitary.UFSelectionModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The old residual and commutator together meet the required tolerance. -/
theorem rayleigh_joint_error (C t τ δ x : ℝ) (hC : 0 ≤ C) (ht : 0 < t) (hx : x ≤ τ) (h : (2 * (1 + t * C + t)) * τ ≤ δ) : 2 * ((1 + t * C) * x + t * τ) ≤ δ := by
  have hnonneg : 0 ≤ 1 + t * C := by
    have hmul : 0 ≤ t * C := mul_nonneg (le_of_lt ht) hC
    linarith
  have hx' := mul_le_mul_of_nonneg_left hx hnonneg
  linarith only [hx', h]

end BMSZ.Theory.Paper.JAMS
