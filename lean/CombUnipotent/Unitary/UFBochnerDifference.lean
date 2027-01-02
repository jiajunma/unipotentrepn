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

/-- Subtract the constant vector inside an integral of mass one. -/
theorem frequency_bochner_difference [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (μ : Measure Ω)
    (f : Ω → ℂ) (b : Ω → G) (v : V) (hi : Integrable f μ)
    (hI : Integrable (fun t => f t • U (b t) v) μ) (h1 : (∫ t, f t ∂μ) = 1) :
    (∫ t, f t • U (b t) v ∂μ) - v = ∫ t, (f t • U (b t) v - f t • v) ∂μ := by
  calc
    (∫ t, f t • U (b t) v ∂μ) - v =
        (∫ t, f t • U (b t) v ∂μ) - ∫ t, f t • v ∂μ := by
          rw [integral_smul_const, h1, one_smul]
    _ = ∫ t, (f t • U (b t) v - f t • v) ∂μ :=
      (integral_sub hI (hi.smul_const v)).symm

end BMSZ.Theory.Paper.JAMS
