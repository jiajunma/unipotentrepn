import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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

/-- The action integral has norm at most the mass bound times the vector norm. -/
theorem frequency_bochner_norm [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (μ : Measure Ω) (f : Ω → ℂ) (b : Ω → G) (v : V) (M : ℝ) (hi : Integrable f μ) (hM : (∫ t, ‖f t‖ ∂μ) ≤ M) : ‖(∫ t, f t • U (b t) v ∂μ)‖ ≤ M * ‖v‖ := by
  apply frequency_bochner_major μ f (fun t => f t • U (b t) v) M hi hM ‖v‖ (norm_nonneg v)
  intro t
  calc
    ‖f t • U (b t) v‖ = ‖f t‖ * ‖v‖ := by
      rw [norm_smul, (U (b t)).norm_map]
    _ ≤ ‖f t‖ * ‖v‖ := le_rfl

end BMSZ.Theory.Paper.JAMS
