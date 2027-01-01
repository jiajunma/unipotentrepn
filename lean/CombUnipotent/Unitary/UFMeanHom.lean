import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFTestScalar
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Nonnegative real homogeneity of the weighted test including zero. -/
theorem compact_test_nonnegative_smul (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (b : ℝ) (v : V) (hb : 0 ≤ b) : compactTestNorm U P H a (b • v) = b * compactTestNorm U P H a v := by
  rw [← Complex.coe_smul, compactTestNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg hb]

end BMSZ.Theory.Paper.JAMS
