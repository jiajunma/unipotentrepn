import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import CombUnipotent.Unitary.UFBochnerStep
import CombUnipotent.Unitary.UFBochnerQuarter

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

/-- The first Bochner average satisfies the required quarter bound on the invariant domain. -/
theorem frequency_bochner_domain [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (J : W →ₗᵢ[ℂ] V) (D : ι → W →ₗ[ℂ] W) (μ : Measure Ω) (f : Ω → ℂ) (x y : W) (q : Ω → ℝ → G) (z : Ω → ι → ℝ) (h : ℝ) (hq : ∀ t, f t ≠ 0 → q t 0 = 1) (hz : ∀ t, f t ≠ 0 → (∑ i, |z t i|) ≤ h / 8) (hd : ∀ t, f t ≠ 0 → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun r => U (q t r) (J x)) (U (q t s) (J (∑ j, z t j • D j x))) s) (hi : Integrable f μ) (hI : Integrable (fun t => f t • U (q t 1) (J x)) μ) (h1 : (∫ t, f t ∂μ) = 1) (hM : (∫ t, ‖f t‖ ∂μ) ≤ 1) (hy : J y = (∫ t, f t • U (q t 1) (J x) ∂μ)) (hx : h * ‖fun j => D j x‖ ≤ 2) : ‖y - x‖ ≤ 1 / 4 := by
  rw [← J.norm_map (y - x), map_sub, hy]
  apply frequency_bochner_quarter U μ f (fun t => q t 1) (J x) hi hI h1 hM
  intro t ht
  exact frequency_bochner_step U J D (z t) x (q t) (hq t ht) (hd t ht) h (hz t ht) hx

end BMSZ.Theory.Paper.JAMS
