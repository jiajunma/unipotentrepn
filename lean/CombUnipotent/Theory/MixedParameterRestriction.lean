import CombUnipotent.Theory.MixedParameterFlagArbitrary
import CombUnipotent.Theory.SectionFlagAction
import CombUnipotent.Orbit.LeviAction

/-! # The diagonal blocks of the stabilizer on the real flag -/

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


theorem stable : ∀ x ∈ P, g.val.val x ∈ P := fun x ↦ (g.property x).mpr

theorem perp : ∀ x ∈ S.space.B.orthogonal P, g.val.val x ∈ S.space.B.orthogonal P :=
  SmoothInduction.preserve_perp g.val.property.1 (stable g)

/-- Restriction of the matrix action to the isotropic space. -/
def restriction : stabilizer S P →* centralizing hp.real.op where
  toFun h := ⟨{
    toLinearMap := h.val.val.toLinearMap.restrict (stable h)
    invFun := fun x ↦ ⟨h.val.val.symm x,(h.property _).mp (by
      rw [LinearEquiv.apply_symm_apply]
      exact x.property)⟩
    left_inv := fun x ↦ Subtype.ext (h.val.val.symm_apply_apply x)
    right_inv := fun x ↦ Subtype.ext (h.val.val.apply_symm_apply x) },
    fun x ↦ Subtype.ext (h.val.property.2 x)⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)

theorem restriction_apply (x : P) : ((restriction hp g).val x).val = g.val.val x := rfl

/-- The actual operator on the nondegenerate middle in Witt coordinates. -/
def coreMap : Module.End ℂ (Isotropic.middle S.space P) :=
  hp.middleEquiv.symm.conj
    (Orbit.Levi.quotientEnd (T := g.val.val.toLinearMap) (stable g) (perp g))

theorem core_map (x : Isotropic.middle S.space P) :
    hp.middleEquiv (coreMap hp g x) =
      Orbit.Levi.quotientEnd (T := g.val.val.toLinearMap) (stable g) (perp g)
        (hp.middleEquiv x) := by
  change hp.middleEquiv (hp.middleEquiv.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem mod_flag (x : Isotropic.middle S.space P) :
    g.val.val x - (coreMap hp g x).val ∈ P := by
  exact (Submodule.Quotient.eq (P.submoduleOf (S.space.B.orthogonal P))
    (x := (g.val.val.toLinearMap.restrict (perp g))
      (Submodule.inclusion (middle_le S.space P) x))
    (y := Submodule.inclusion (middle_le S.space P) (coreMap hp g x))).mp (core_map hp g x).symm

theorem core_unique (x y : Isotropic.middle S.space P) (h : g.val.val x - y.val ∈ P) :
    coreMap hp g x = y := by
  have e : (coreMap hp g x).val - y.val ∈ P := by
    simpa only [sub_sub_sub_cancel_left] using P.sub_mem h (mod_flag hp g x)
  apply Subtype.ext
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp hp.middle_disjoint _ e
    ((Isotropic.middle S.space P).sub_mem (coreMap hp g x).property y.property))

end Flag

end BMSZ.Theory.MixedParameter
