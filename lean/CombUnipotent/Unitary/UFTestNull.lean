import CombUnipotent.Unitary.UFTestKernel
import CombUnipotent.Unitary.UFTestNonneg
import CombUnipotent.Unitary.UFTestPositive
import CombUnipotent.Unitary.UFTestContribution
import CombUnipotent.Unitary.UFTestLower
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The zero set of the weighted norm is exactly the common kernel. -/
theorem compactTestNorm_zero_iff_mem (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (v : V) : compactTestNorm U P H a v = 0 ↔ v ∈ compactTestKernel U P := by
  constructor
  · intro h
    rw [compactTestKernel_mem]
    intro g
    have hterm_le := compactTestTerm_le U P H a hH ha hc v g
    rw [h] at hterm_le
    have hnn := compactTestTerm_nonneg U P H a hH v g
    have hzero : compactTestTerm U P H a v g = 0 := le_antisymm hterm_le hnn
    rw [compactTestTerm] at hzero
    have hw : 0 < H g ^ (-a) := compactTest_weight_pos H a hH g
    have hnorm : ‖P (U g v)‖ = 0 := by
      rcases mul_eq_zero.mp hzero with h1 | h2
      · exact (hw.ne' h1).elim
      · exact h2
    exact norm_eq_zero.mp hnorm
  · intro hv
    rw [compactTestKernel_mem] at hv
    rw [compactTestNorm]
    apply le_antisymm
    · apply ciSup_le
      intro g
      exact le_of_eq (by rw [compactTestTerm, hv g, norm_zero, mul_zero])
    · exact compactTestNorm_nonneg U P H a hH ha hc v

end BMSZ.Theory.Paper.JAMS
