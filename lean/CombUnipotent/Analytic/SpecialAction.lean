import CombUnipotent.Analytic.SpecialSpace
import CombUnipotent.Analytic.SpecialTrace
import CombUnipotent.Analytic.UnitConjugation

/-! # The ambient linear action restricted to traceless matrices -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A general linear change of basis acts on the traceless subspace by conjugation. -/
def specialAct (g : Matrix.GeneralLinearGroup ι ℂ) : SpecialLie ι →ₗ[ℂ] SpecialLie ι :=
  ((unitAdj (Matrix ι ι ℂ) g).toLinearMap.comp specialIncl).codRestrict
    (LieAlgebra.SpecialLinear.sl ι ℂ).toSubmodule
    (fun x ↦ (matrix_trace_conjugation g x.val).trans x.property)

end BMSZ.Counting.Analytic
