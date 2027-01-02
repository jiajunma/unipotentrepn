import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import CombUnipotent.Unitary.UFTestPositive
import CombUnipotent.Unitary.UFTestModel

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

/-- Each weighted translate is the norm of a continuous linear operator. -/
theorem frequency_bochner_test [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (g : G) :
    ∃ L : V →L[ℂ] V, ∀ v, ‖L v‖ = compactTestTerm U P H α v g := by
  refine ⟨((H g ^ (-α) : ℝ) : ℂ) •
    (P.comp (U g).toContinuousLinearEquiv.toContinuousLinearMap), ?_⟩
  intro v
  change ‖((H g ^ (-α) : ℝ) : ℂ) • P (U g v)‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (compactTest_weight_pos H α hH g)] <;> rfl

end BMSZ.Theory.Paper.JAMS
