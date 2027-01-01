import CombUnipotent.Unitary.UFHeightShiftLe
import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Exact preservation without requiring height one. -/
theorem compactTestNorm_right_invariant (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (i : K →* G) (hK : ∀ g k, H (g * i k) = H g) (v : V) (k : K) : compactTestNorm U P H a (U (i k) v) = compactTestNorm U P H a v := by
  have hvec : U (i k⁻¹) (U (i k) v) = v := by
    calc
      U (i k⁻¹) (U (i k) v) = U (i k⁻¹ * i k) v :=
        (compactTest_mul_apply U (i k⁻¹) (i k) v).symm
      _ = U (i (k⁻¹ * k)) v := by rw [map_mul i]
      _ = U (i 1) v := by rw [inv_mul_cancel]
      _ = U 1 v := by rw [map_one i]
      _ = v := by simp
  have hrev := compactTestNorm_right_le U P H a hH ha hP i hK (U (i k) v) k⁻¹
  rw [hvec] at hrev
  exact le_antisymm (compactTestNorm_right_le U P H a hH ha hP i hK v k) hrev

end BMSZ.Theory.Paper.JAMS
