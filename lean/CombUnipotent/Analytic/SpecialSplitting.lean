import CombUnipotent.Analytic.SpecialProjection
import CombUnipotent.Analytic.SpecialInclusion

/-! # The Lie retraction and scalar coordinate map -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reassemble the traceless summand and the scalar matrix. -/
def specialAssemble : (SpecialLie ι × ℂ) →ₗ[ℂ] Matrix ι ι ℂ :=
  specialIncl.comp (LinearMap.fst ℂ _ _) + (LinearMap.snd ℂ _ _).smulRight 1

variable [Nonempty ι]

/-- The scalar line is central, so projection onto the trace kernel is a Lie map. -/
def specialProj : Matrix ι ι ℂ →ₗ⁅ℂ⁆ SpecialLie ι where
  toLinearMap := traceFree.codRestrict (LieAlgebra.SpecialLinear.sl ι ℂ).toSubmodule
    (fun x ↦ trace_free_trace x)
  map_lie' {x y} := Subtype.ext ((trace_free_lie x y).trans (trace_free_bracket x y).symm)

/-- Both components of a matrix in positive dimension. -/
def specialSplit : Matrix ι ι ℂ →ₗ[ℂ] SpecialLie ι × ℂ :=
  specialProj.toLinearMap.prod scalarPart

end BMSZ.Counting.Analytic
