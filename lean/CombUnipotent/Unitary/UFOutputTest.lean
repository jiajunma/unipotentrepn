import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import CombUnipotent.Unitary.UFTestScalar
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The weighted test on the domain is absolutely homogeneous over the reals. -/
theorem frequency_output_test (S : ClassicalGroup) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (J : W →ₗᵢ[ℂ] V) (C : ℕ → ℝ) (n : ℕ) (t : ℝ) (x : W) : C n * compactTestNorm U P H α (J (t • x)) = |t| * (C n * compactTestNorm U P H α (J x)) := by
  rw [← Complex.coe_smul, map_smul, compactTestNorm_smul U P H α, Complex.norm_real, Real.norm_eq_abs]
  exact mul_left_comm _ _ _

end BMSZ.Theory.Paper.JAMS
