import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The test is absolutely homogeneous for complex scalars. -/
theorem compactTestNorm_smul (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (z : ℂ) (v : V) : compactTestNorm U P H a (z • v) = ‖z‖ * compactTestNorm U P H a v := by
  have hterm : ∀ g : G, compactTestTerm U P H a (z • v) g =
      ‖z‖ * compactTestTerm U P H a v g := by
    intro g
    simp only [compactTestTerm, map_smul, norm_smul]
    ring
  unfold compactTestNorm
  rw [Real.mul_iSup_of_nonneg (f := fun g : G => compactTestTerm U P H a v g) (norm_nonneg z)]
  simp only [hterm]

end BMSZ.Theory.Paper.JAMS
