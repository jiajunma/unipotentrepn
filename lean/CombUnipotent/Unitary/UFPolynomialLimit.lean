import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFTestLower
import CombUnipotent.Unitary.UFDyadicLimit
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The positive multiples of the compact test at the bad units tend to zero. -/
theorem frequency_polynomial_limit (S : ClassicalGroup) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (J : W →ₗᵢ[ℂ] V) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (w : ℕ → W) (hw : ∀ i, C i * compactTestNorm U P H α (J (w i)) < ((2 : ℝ)^i)⁻¹) : Tendsto (fun i => C i * compactTestNorm U P H α (J (w i))) atTop (𝓝 0) := by
  exact squeeze_zero (fun i => mul_nonneg (hC i) (compactTestNorm_nonneg U P H α hH ha hc (J (w i)))) (fun i => (hw i).le) (dyadic_mesh_tendsto (fun i => i) (fun _ => le_rfl))

end BMSZ.Theory.Paper.JAMS
