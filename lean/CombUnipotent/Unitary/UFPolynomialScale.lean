import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFDomainScale

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The derivative supremum is homogeneous for positive real scalars. -/
theorem frequency_polynomial_scale (D : ι → W →ₗ[ℂ] W) (b : ℝ) (x : W) (hb : 0 < b) : ‖fun i => D i (b • x)‖ = b * ‖fun i => D i x‖ := by
  have he : b • x = (b : ℂ) • x := (Complex.coe_smul b x).symm
  simp only [he, map_smul]
  exact frequency_domain_scale D x b hb.le

end BMSZ.Theory.Paper.JAMS
