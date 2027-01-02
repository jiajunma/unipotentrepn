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

/-- The scaled derivative errors vanish along the selected units. -/
theorem frequency_sample_residual (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (D : ι → W →ₗ[ℂ] W) (h : ℕ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hd : ∀ i n, N ≤ n → ∀ y, ‖(h n : ℂ) • D i (A none n y) - Complex.I • A (some i) n y‖ ≤ r n * ‖y‖) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hN : ∀ n, N ≤ k n) (v : ℕ → W) (hv : ∀ n, ‖v n‖ = 1) (i : ι) : Tendsto (fun n => (h (k n) : ℂ) • D i (A none (k n) (v n)) - Complex.I • A (some i) (k n) (v n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (hr.comp hk)
  simpa [hv n] using hd i (k n) (hN n) (v n)

end BMSZ.Theory.Paper.JAMS
