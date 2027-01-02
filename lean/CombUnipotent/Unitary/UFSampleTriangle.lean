import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFTestTriangle
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The scaled projection test on the given domain is subadditive. -/
theorem frequency_sample_triangle (S : ClassicalGroup) [CompleteSpace V]
    (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ)
    (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖)
    (J : W →ₗᵢ[ℂ] V) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (n : ℕ) (x y : W) :
    C n * compactTestNorm U P H α (J (x + y)) ≤
      C n * compactTestNorm U P H α (J x) + C n * compactTestNorm U P H α (J y) := by
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (compactTestNorm_add_le U P H α hH ha hc (J x) (J y)) (hC n)

end BMSZ.Theory.Paper.JAMS
