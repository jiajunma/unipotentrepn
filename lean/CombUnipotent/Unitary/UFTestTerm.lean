import CombUnipotent.Unitary.UFTestSmall
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The Hilbert norm bounds each test. -/
theorem compactTestTerm_le_norm (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (v : V) (g : G) : compactTestTerm U P H a v g ≤ ‖v‖ := by
  calc
    compactTestTerm U P H a v g = H g ^ (-a) * ‖P (U g v)‖ := rfl
    _ ≤ 1 * ‖P (U g v)‖ :=
      mul_le_mul_of_nonneg_right (compactTest_weight_le H a hH ha g) (norm_nonneg _)
    _ = ‖P (U g v)‖ := one_mul _
    _ ≤ ‖U g v‖ := hc _
    _ = ‖v‖ := (U g).norm_map v

end BMSZ.Theory.Paper.JAMS
