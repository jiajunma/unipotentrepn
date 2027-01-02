import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import CombUnipotent.Unitary.UFCompactPathEndpoint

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

/-- The one-parameter derivative bounds the displacement on the small support. -/
theorem frequency_bochner_step (U : G →* (V ≃ₗᵢ[ℂ] V)) (J : W →ₗᵢ[ℂ] V) (D : ι → W →ₗ[ℂ] W) (z : ι → ℝ) (x : W) (q : ℝ → G) (hq : q 0 = 1) (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => U (q s) (J x)) (U (q t) (J (∑ j, z j • D j x))) t) (h : ℝ) (hz : (∑ j, |z j|) ≤ h / 8) (hx : h * ‖fun j => D j x‖ ≤ 2) : ‖U (q 1) (J x) - J x‖ ≤ 1 / 4 := by
  refine le_trans (frequency_path_endpoint U J D z x q hq hd) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) ?_
  rw [div_mul_eq_mul_div]
  linarith only [hx]

end BMSZ.Theory.Paper.JAMS
