import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Group.Constructions
import CombUnipotent.Unitary.UFDomainScale

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A common bound on the embedded derivatives controls the scaled tuple norm including the empty family. -/
theorem frequency_domain_bound (J : W →ₗᵢ[ℂ] V) (D : ι → W →ₗ[ℂ] W) (x : W) (b : ℝ) (hb : 0 ≤ b) (r : ℝ) (hr : 0 ≤ r) (ht : ∀ i, ‖J ((b : ℂ) • D i x)‖ ≤ r) : b * ‖fun i => D i x‖ ≤ r := by
  rw [← frequency_domain_scale D x b hb]
  apply (pi_norm_le_iff_of_nonneg hr).2
  intro i
  simpa only [J.norm_map] using ht i

end BMSZ.Theory.Paper.JAMS
