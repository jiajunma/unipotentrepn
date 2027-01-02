import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Group.Constructions

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Residual convergence on the invariant domain gives the identity residual on the Hilbert space. -/
theorem frequency_domain_residual (S : ClassicalGroup) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (D : ι → W →ₗ[ℂ] W) (h : ℕ → ℝ) (u : ℕ → W) (ξ : ι → ℝ) (he : ∀ i, Tendsto (fun n : ℕ => (h n : ℂ) • D i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) : ∀ i, Tendsto (fun n : ℕ => J ((h n : ℂ) • D i (T 1 (u n))) - (Complex.I * (ξ i : ℂ)) • J (u n)) atTop (𝓝 (0)) := by
  intro i
  simpa [Function.comp_def, map_one, map_zero, map_sub, map_smul] using
    (J.continuous.tendsto 0).comp (he i)

end BMSZ.Theory.Paper.JAMS
