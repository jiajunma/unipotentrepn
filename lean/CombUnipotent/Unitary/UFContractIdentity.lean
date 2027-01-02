import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The residual hypothesis at the identity is the scaled operator residual. -/
theorem frequency_contract_identity (S : ClassicalGroup) (D : ℕ → ι → V →ₗ[ℂ] V) (h : ℕ → ℝ) (u : ℕ → V) (ξ : ι → ℝ) (y : ℕ → S.G → ι → V) (hy : ∀ n i, y n 1 i = ((h n : ℂ) • D n i) (u n)) (he : ∀ i, Tendsto (fun n : ℕ => (fun n : ℕ => fun i => (h n : ℂ) • D n i) n i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) : ∀ i, Tendsto (fun n : ℕ => y n 1 i - (Complex.I * ((ξ i) : ℂ)) • u n) atTop (𝓝 (0)) := by
  intro i
  simpa only [hy] using he i

end BMSZ.Theory.Paper.JAMS
