import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Right invariance reindexes every term of the weighted test. -/
theorem compactTestTerm_right (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (i : K →* G) (hK : ∀ g k, H (g * i k) = H g) (v : V) (k : K) (g : G) : compactTestTerm U P H a (U (i k) v) g = compactTestTerm U P H a v (g * i k) := by
  simp only [compactTestTerm, hK, compactTest_mul_apply]

end BMSZ.Theory.Paper.JAMS
