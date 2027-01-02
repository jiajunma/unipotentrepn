import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The trace-dual combination is the matrix of the raised covector. -/
theorem frequency_contract_matrix (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (e : Module.Basis κ ℂ S.V) (ξ : ι → ℝ) : LinearMap.toMatrix e e (raised S.sig a ξ).val = (∑ i, (ξ i : ℂ) • LinearMap.toMatrix e e (dualAxis S.sig a i).val) := by
  rw [BMSZ.Howe.Scale.raised_val S.sig a ξ]
  simp only [map_sum, map_smul]

end BMSZ.Theory.Paper.JAMS
