import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The same word bound works at all the selected dyadic scales. -/
theorem frequency_polynomial_words (D : ι → W →ₗ[ℂ] W) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ L : ℝ, ∀ n, N ≤ n → ∀ y, ‖frequencyWord (fun i => (((2 : ℝ)^n)⁻¹ : ℂ) • D i) w (A none n y)‖ ≤ L * ‖y‖) (n : ℕ → ℕ) (hn : ∀ i, i ≤ n i) : ∀ w : List ι, w.length < Fintype.card κ → ∃ L : ℝ, ∀ i, N ≤ i → ∀ y, ‖frequencyWord (fun j => (((2 : ℝ)^(n i))⁻¹ : ℂ) • D j) w (A none (n i) y)‖ ≤ L * ‖y‖ := by
  intro w hw
  obtain ⟨L, hL⟩ := hb w hw
  exact ⟨L, fun i hi y => hL (n i) (hi.trans (hn i)) y⟩

end BMSZ.Theory.Paper.JAMS
