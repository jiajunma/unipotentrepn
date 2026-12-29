import CombUnipotent.Analytic.SpecialConjugation
import CombUnipotent.Analytic.SpecialNormalization

/-! # Adjoint representations on the traceless subspace -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ambient change of basis as a representation on the traceless subspace. -/
def specialAmbient (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.GeneralLinearGroup ι ℂ →* (SpecialLie ι ≃ₗ[ℂ] SpecialLie ι) where
  toFun g :=
    { (specialAct g) with
      invFun := specialAct g⁻¹
      left_inv := fun x ↦
        (special_act_mul g⁻¹ g x).symm.trans
          ((congrArg (fun k ↦ specialAct k x) (inv_mul_cancel g)).trans (special_act_one x))
      right_inv := fun x ↦
        (special_act_mul g g⁻¹ x).symm.trans
          ((congrArg (fun k ↦ specialAct k x) (mul_inv_cancel g)).trans (special_act_one x)) }
  map_one' := LinearEquiv.ext special_act_one
  map_mul' g h := LinearEquiv.ext (special_act_mul g h)

/-- Adjoint representation of the determinant-one group. -/
def specialAdj (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.SpecialLinearGroup ι ℂ →* (SpecialLie ι ≃ₗ[ℂ] SpecialLie ι) :=
  (specialAmbient ι).comp Matrix.SpecialLinearGroup.toGL

end BMSZ.Counting.Analytic
