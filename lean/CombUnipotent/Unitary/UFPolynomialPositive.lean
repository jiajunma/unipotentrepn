import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- One lower bound applies to every selected unit on the same tail. -/
theorem frequency_polynomial_positive (D : ι → W →ₗ[ℂ] W) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (c : ℝ) (hc0 : ∀ n, N ≤ n → ∀ y, ‖y‖ = 1 → ((2 : ℝ)^n)⁻¹ * ‖fun i => D i y‖ ≤ 2 → c ≤ (⟪A none n y,y⟫_ℂ).re) (n : ℕ → ℕ) (hn : ∀ i, i ≤ n i) (w : ℕ → W) (hw : ∀ i, ‖w i‖ = 1) (hd : ∀ i, ((2 : ℝ)^(n i))⁻¹ * ‖fun j => D j (w i)‖ ≤ 2) : ∃ m, ∀ i, m ≤ i → c ≤ (⟪A none (n i) (w i),w i⟫_ℂ).re := by
  refine ⟨N, ?_⟩
  intro i hi
  exact hc0 (n i) (hi.trans (hn i)) (w i) (hw i) (hd i)

end BMSZ.Theory.Paper.JAMS
