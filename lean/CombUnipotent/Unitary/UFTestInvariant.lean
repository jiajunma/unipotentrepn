import CombUnipotent.Unitary.UFTestTranslate
import CombUnipotent.Unitary.UFTestAction
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- A translation of symmetric height one preserves the norm. -/
theorem compactTestNorm_height_one (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (hs : ∀ g, H g⁻¹ = H g) (h : G) (hh : H h = 1) (v : V) : compactTestNorm U P H a (U h v) = compactTestNorm U P H a v := by
  have h₁ := compactTestNorm_translate U P H a hH ha hc hm h v
  rw [hh, Real.one_rpow, one_mul] at h₁
  have h₂ := compactTestNorm_translate U P H a hH ha hc hm h⁻¹ (U h v)
  have hvec : U h⁻¹ (U h v) = v := by
    rw [← compactTest_mul_apply U h⁻¹ h v]
    simp
  have hscalar : H h⁻¹ ^ a = 1 := by
    rw [hs h, hh, Real.one_rpow]
  rw [hvec, hscalar, one_mul] at h₂
  exact le_antisymm h₁ h₂

end BMSZ.Theory.Paper.JAMS
