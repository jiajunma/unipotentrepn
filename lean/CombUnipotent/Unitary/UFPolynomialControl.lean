import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Uniform test control persists after selection and arbitrary nonnegative rescaling. -/
theorem frequency_polynomial_control (S : ClassicalGroup) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (J : W →ₗᵢ[ℂ] V) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (K : ℝ) (hB : ∀ j n, N ≤ n → ∀ y, compactTestNorm U P H α (J (A j n y)) ≤ K * compactTestNorm U P H α (J y)) (n : ℕ → ℕ) (hn : ∀ i, i ≤ n i) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) : ∀ j i, N ≤ i → ∀ y, C i * compactTestNorm U P H α (J (A j (n i) y)) ≤ K * (C i * compactTestNorm U P H α (J y)) := by
  intro j i hi y
  have h := mul_le_mul_of_nonneg_left (hB j (n i) (hi.trans (hn i)) y) (hC i)
  rw [mul_left_comm (C i) K] at h
  exact h

end BMSZ.Theory.Paper.JAMS
