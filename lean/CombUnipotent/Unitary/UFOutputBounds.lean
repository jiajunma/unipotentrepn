import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import CombUnipotent.Unitary.UFOutputLinear
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The same cutoff transfers all strictly shorter word bounds from the first output. -/
theorem frequency_output_bounds (D : ι → W →ₗ[ℂ] W) (h : ℕ → ℝ) (x : ℕ → W) (s : ℝ) (N : ℕ) (ht : ∀ n, ‖x (n+N)‖⁻¹ ≤ s⁻¹ + 1) (hb : ∀ w : List ι, w.length < Fintype.card κ → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h n : ℂ) • D i) w (x n)‖ ≤ C) : ∀ w : List ι, w.length < Fintype.card κ → ∃ C : ℝ, ∀ n, ‖frequencyWord (fun i => (h (n+N) : ℂ) • D i) w (‖x (n+N)‖⁻¹ • x (n+N))‖ ≤ C := by
  intro w hw
  obtain ⟨A, hA⟩ := hb w hw
  refine ⟨(s⁻¹ + 1) * |A|, fun n => ?_⟩
  rw [frequency_output_linear, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact mul_le_mul (ht n) ((hA (n + N)).trans (le_abs_self _)) (norm_nonneg _) ((inv_nonneg.mpr (norm_nonneg _)).trans (ht n))

end BMSZ.Theory.Paper.JAMS
