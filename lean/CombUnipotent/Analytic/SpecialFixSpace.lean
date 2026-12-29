import CombUnipotent.Analytic.SpecialCentralizers

/-! # The centralizer as a product with the scalar direction -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

/-- Remove the redundant membership condition on the scalar coordinate. -/
def withScalarEquiv {V : Type*} [AddCommGroup V] [Module ℂ V] (P : Submodule ℂ V) :
    ↥(P.prod (⊤ : Submodule ℂ ℂ)) ≃ₗ[ℂ] P × ℂ where
  toFun x := (⟨x.val.1, x.property.1⟩, x.val.2)
  invFun x := ⟨(x.1.val, x.2), x.1.property, Submodule.mem_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In the centralizer the same projection separates the scalar line. -/
def specialFixEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (x : SpecialLie ι) :
    lieFix (specialIncl x) ≃ₗ[ℂ] lieFix x × ℂ :=
  (specialEquiv.ofSubmodules _ _ (special_fix_split x)).trans (withScalarEquiv (lieFix x))

end BMSZ.Counting.Analytic
