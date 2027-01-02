import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Inverse adjoint coordinates compute the coaction on the specified covering group. -/
theorem frequency_contract_coordinate (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (ξ : ι → ℝ) (g : S.G) (j : ι) : coaction a g ξ j = (∑ i, a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i * ξ i) := by
  unfold coaction coaxis
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

end BMSZ.Theory.Paper.JAMS
