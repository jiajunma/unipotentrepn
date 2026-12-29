import CombUnipotent.Analytic.RestrictionAdjoint

/-! # Principal generators and adjoint exponentials on the traceless summand -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie
set_option maxHeartbeats 1600000
local instance (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsTopologicalAddGroup (SpecialLie ι) :=
  inferInstanceAs (IsTopologicalAddGroup (LieAlgebra.SpecialLinear.sl ι ℂ).toSubmodule)
local instance (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsTopologicalRing (SpecialLie ι →L[ℂ] SpecialLie ι) := by
  have general (L : Type _) [ComplexLie L] [FiniteDimensional ℂ L] :
      IsTopologicalRing (L →L[ℂ] L) := inferInstance
  exact general (SpecialLie ι)

theorem special_adjoint_exponential {ι : Type*} [Fintype ι] [DecidableEq ι] (x v : SpecialLie ι) :
    specialAct (unitExp (specialIncl x)) v = NormedSpace.exp (LinearMap.toContinuousLinearMap
      (toEnd ℂ (SpecialLie ι) (SpecialLie ι) x)) v := by
  apply special_incl_injective
  rw [special_act_incl, exp_commutator_apply]
  exact (lie_map_exp_adjoint (LieAlgebra.SpecialLinear.sl ι ℂ).incl x v).symm

theorem special_proj_semisimple {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {X : Matrix ι
    ι ℂ} (hx : SemisimpleElement X) :
    SemisimpleElement (specialProj X) := by
  exact lie_map_semisimple_surj (L := Matrix ι ι ℂ) (M := SpecialLie ι)
    (specialProj (ι := ι)) (special_proj_surjective (ι := ι)) (x := X) hx

theorem special_proj_principal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {X : Matrix ι ι
    ℂ} (hx : PrincipalGenerators X) :
    PrincipalGenerators (specialProj X) := by
  exact lie_map_principal_surj (L := Matrix ι ι ℂ) (M := SpecialLie ι)
    (specialProj (ι := ι)) (special_proj_surjective (ι := ι)) (p := X) hx

theorem special_neutral_projection {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (p :
    SpecialLie ι) (hp : PrincipalGenerators (specialIncl p)) :
    PrincipalGenerators p := by
  have h := lie_map_principal_surj
    (L := Matrix ι ι ℂ) (M := SpecialLie ι)
    (specialProj (ι := ι)) (special_proj_surjective (ι := ι))
    (p := specialIncl p) hp
  rw [special_proj_incl (ι := ι) p] at h
  exact h

end BMSZ.Counting.Analytic
