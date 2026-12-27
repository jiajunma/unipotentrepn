import CombUnipotent.Theory.MixedParameterRestriction

/-! # The action on the middle space is a real isometry -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module LinearMap ClassicalSpace Orbit.Isotropic
variable {S : Stage} {P : Submodule ℂ S.V} (hp : Isotropic S.space P)
  (g : stabilizer S P)


theorem core_one (x : Isotropic.middle S.space P) : coreMap hp 1 x = x := by
  apply core_unique
  exact sub_self x.val ▸ P.zero_mem

theorem core_mul (h : stabilizer S P) (x : Isotropic.middle S.space P) :
    coreMap hp (g*h) x = coreMap hp g (coreMap hp h x) := by
  apply core_unique
  have e := stable g _ (mod_flag hp h x)
  rw [map_sub] at e
  have a := P.add_mem e (mod_flag hp g (coreMap hp h x))
  rw [sub_add_sub_cancel] at a
  exact a

theorem core_real (x : Isotropic.middle S.space P) :
    hp.adapted.space.J (coreMap hp g x) = coreMap hp g (hp.adapted.space.J x) := by
  symm
  apply core_unique
  have e := hp.real _ (mod_flag hp g x)
  rw [map_sub,g.val.property.2] at e
  exact e

theorem core_form (x y : Isotropic.middle S.space P) :
    hp.adapted.space.B (coreMap hp g x) (coreMap hp g y) = hp.adapted.space.B x y := by
  have e := perp g _ (middle_le S.space P y.property) _ (mod_flag hp g x)
  have e' := middle_le S.space P (coreMap hp g x).property _ (mod_flag hp g y)
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at e
  have r : S.space.B (coreMap hp g x) (g.val.val y - (coreMap hp g y).val) = 0 := by
    rw [S.space.B_swap,e',mul_zero]
  rw [map_sub,sub_eq_zero] at r
  exact r.symm.trans (e.symm.trans (g.val.property.1 _ _))

def coreAction : stabilizer S P →* hp.adapted.space.realGroup where
  toFun h := ⟨{
    toLinearMap := coreMap hp h
    invFun := coreMap hp h⁻¹
    left_inv := fun x ↦ by
      change coreMap hp h⁻¹ (coreMap hp h x) = x
      rw [← core_mul,inv_mul_cancel,core_one]
    right_inv := fun x ↦ by
      change coreMap hp h (coreMap hp h⁻¹ x) = x
      rw [← core_mul,mul_inv_cancel,core_one] },
    core_form hp h,core_real hp h⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact core_one hp x
  map_mul' a b := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact core_mul hp a b x

theorem core_det :
    (coreAction hp g).val.toLinearMap.det = g.val.val.toLinearMap.det := by
  change (coreMap hp g).det = _
  refine (LinearMap.det_conj
    (Orbit.Levi.quotientEnd (T := g.val.val.toLinearMap) (stable g) (perp g))
      hp.middleEquiv.symm).trans ?_
  exact (SmoothInduction.det_middle hp.null g.val.property.1 (stable g)).symm

end Flag

end BMSZ.Theory.MixedParameter
