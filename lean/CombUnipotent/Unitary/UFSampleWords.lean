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

/-- Each prescribed word has one bound along the selected sequence. -/
theorem frequency_sample_words
    (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (D : ι → W →ₗ[ℂ] W) (h : ℕ → ℝ)
    (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ L : ℝ, ∀ n, N ≤ n → ∀ y, ‖frequencyWord (fun i => (h n : ℂ) • D i) w (A none n y)‖ ≤ L * ‖y‖)
    (k : ℕ → ℕ) (hN : ∀ n, N ≤ k n) (v : ℕ → W) (hv : ∀ n, ‖v n‖ = 1) :
    ∀ w : List ι, w.length < Fintype.card κ → ∃ L : ℝ, ∀ n, ‖frequencyWord (fun i => (h (k n) : ℂ) • D i) w (A none (k n) (v n))‖ ≤ L := by
  intro w hw
  obtain ⟨L, hL⟩ := hb w hw
  refine ⟨L, fun n => ?_⟩
  have h' := hL (k n) (hN n) (v n)
  rw [hv n, mul_one] at h'
  exact h'

end BMSZ.Theory.Paper.JAMS
