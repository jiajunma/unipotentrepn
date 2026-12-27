import CombUnipotent.Theory.MixedParameterQuaternionAction

/-! # Change of basis compatible with the real structure -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Scalar
open Module ClassicalSpace Matrix
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
  {J : V →ₗ⋆[ℂ] V} {J' : W →ₗ⋆[ℂ] W}
  (e : V ≃ₗ[ℂ] W) (h : Intertwines J J' e.toLinearMap)


include h in
theorem inverse : Intertwines J' J e.symm.toLinearMap := by
  intro w
  apply e.injective
  change e (J (e.symm w)) = e (e.symm (J' w))
  have a : J' (e (e.symm w)) = e (J (e.symm w)) := h (e.symm w)
  rw [← a,e.apply_symm_apply,e.apply_symm_apply]

include h in
def move : centralizing J →* centralizing J' where
  toFun g := ⟨e.symm.trans (g.val.trans e),by
    intro x
    have a : J' (e (g.val (e.symm x))) = e (J (g.val (e.symm x))) := h _
    have b : J (e.symm x) = e.symm (J' x) := inverse e h _
    exact a.trans (congrArg e ((g.property _).trans (congrArg g.val b)))⟩
  map_one' := Subtype.ext (LinearEquiv.ext (fun x ↦ e.apply_symm_apply x))
  map_mul' g u := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change e (g.val (u.val _)) = e (g.val (e.symm (e (u.val _))))
    rw [e.symm_apply_apply]

include h in
theorem back (g : centralizing J) : move e.symm (inverse e h) (move e h g) = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change e.symm (e (g.val (e.symm (e x)))) = _
  rw [e.symm_apply_apply,e.symm_apply_apply]

include h in
def transfer : centralizing J ≃* centralizing J' where
  __ := move e h
  invFun := move e.symm (inverse e h)
  left_inv := back e h
  right_inv := back e.symm (inverse e h)

end Scalar

end BMSZ.Theory.MixedParameter
