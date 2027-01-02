import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Multiplication by the imaginary unit is a real linear isometry. -/
theorem frequency_output_imaginary (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] : ∃ I : W →ₗᵢ[ℝ] W, ∀ x, I x = Complex.I • x := by
  refine ⟨{ toLinearMap := (Complex.I • (LinearMap.id : W →ₗ[ℂ] W)).restrictScalars ℝ,
             norm_map' := ?_ }, ?_⟩
  · intro x
    change ‖Complex.I • x‖ = ‖x‖
    rw [norm_smul, Complex.norm_I, one_mul]
  · intro x
    rfl

end BMSZ.Theory.Paper.JAMS
