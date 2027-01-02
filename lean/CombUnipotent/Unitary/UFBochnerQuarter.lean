import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import CombUnipotent.Unitary.UFBochnerDifference
import CombUnipotent.Unitary.UFBochnerMajor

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

/-- Displacement on the nonzero set gives a quarter bound for the first average. -/
theorem frequency_bochner_quarter [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (μ : Measure Ω) (f : Ω → ℂ) (b : Ω → G) (v : V) (hi : Integrable f μ) (hI : Integrable (fun t => f t • U (b t) v) μ) (h1 : (∫ t, f t ∂μ) = 1) (hM : (∫ t, ‖f t‖ ∂μ) ≤ 1) (hs : ∀ t, f t ≠ 0 → ‖U (b t) v - v‖ ≤ 1 / 4) : ‖(∫ t, f t • U (b t) v ∂μ) - v‖ ≤ 1 / 4 := by
  rw [frequency_bochner_difference U μ f b v hi hI h1]
  have hmaj := frequency_bochner_major μ f
    (fun t => f t • U (b t) v - f t • v) 1 hi hM (1 / 4) (by norm_num)
    (by
      intro t
      rw [← smul_sub, norm_smul]
      by_cases ht : f t = 0
      · simp [ht]
      · exact mul_le_mul_of_nonneg_left (hs t ht) (norm_nonneg _))
  simpa only [one_mul] using hmaj

end BMSZ.Theory.Paper.JAMS
