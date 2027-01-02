import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open Set BMSZ.Analysis.SectionTen.HarishChandra
variable {G K₀ E I : Type} [Group G] [Group K₀] [TopologicalSpace K₀]
  [IsTopologicalGroup K₀] [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]

/-- A scalar integrable majorant controls the vector integral with a constant factor. -/
theorem frequency_bochner_major [CompleteSpace V] (μ : Measure Ω) (f : Ω → ℂ) (F : Ω → V) (M : ℝ) (hi : Integrable f μ) (hM : (∫ t, ‖f t‖ ∂μ) ≤ M) (C : ℝ) (hC : 0 ≤ C) (h : ∀ t, ‖F t‖ ≤ ‖f t‖ * C) : ‖∫ t, F t ∂μ‖ ≤ M * C := by
  have H := norm_integral_le_of_norm_le (hi.norm.mul_const C)
    (Filter.Eventually.of_forall h)
  rw [integral_mul_const] at H
  exact H.trans (mul_le_mul_of_nonneg_right hM hC)

end BMSZ.Theory.Paper.JAMS
