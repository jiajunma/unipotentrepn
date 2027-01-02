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

/-- A nonnegative real scaling of the derivative tuple scales its norm. -/
theorem frequency_domain_scale (D : ι → W →ₗ[ℂ] W) (x : W) (b : ℝ) (hb : 0 ≤ b) :
    ‖fun i => (b : ℂ) • D i x‖ = b * ‖fun i => D i x‖ := by
  change ‖(b : ℂ) • (fun i => D i x)‖ = b * ‖fun i => D i x‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb]

end BMSZ.Theory.Paper.JAMS
