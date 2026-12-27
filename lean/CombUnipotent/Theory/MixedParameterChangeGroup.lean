import CombUnipotent.Theory.MixedParameterComponent
import CombUnipotent.Orbit.FormClassification

/-! # Transport of the matrix group and of its determinant -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag

open Module LinearMap ClassicalSpace

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {A : ClassicalSpace V} {B : ClassicalSpace W} {e : V ≃ₗ[ℂ] W}
  (h : Preserves A B e)

def change : A.realGroup →* B.realGroup where
  toFun g := ⟨_,(h.symm.trans ((show Preserves A A g.val from
    ⟨rfl,rfl,g.property.1,g.property.2⟩).trans h)).group⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ e.apply_symm_apply x)
  map_mul' g u := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change e (g.val (u.val _)) = e (g.val (e.symm (e (u.val _))))
    rw [e.symm_apply_apply]

theorem change_back (g : A.realGroup) : change h.symm (change h g) = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change e.symm (e (g.val (e.symm (e x)))) = _
  rw [e.symm_apply_apply,e.symm_apply_apply]

def groupEquiv : A.realGroup ≃* B.realGroup where
  __ := change h
  invFun := change h.symm
  left_inv := change_back h
  right_inv := change_back h.symm

theorem group_apply (g : A.realGroup) (x : V) :
    (groupEquiv h g).val (e x) = e (g.val x) := by
  change e (g.val (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem group_det (g : A.realGroup) :
    (groupEquiv h g).val.toLinearMap.det = g.val.toLinearMap.det :=
  LinearMap.det_conj g.val.toLinearMap e

end Flag

end BMSZ.Theory.MixedParameter
