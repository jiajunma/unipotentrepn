import CombUnipotent.Annihilator.AffineMirror

/-! # Weyl actions with a prescribed origin
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Translate the linear action so the chosen weight is fixed. -/
def atWeight (z : B.Weight) : R.weyl →* Equiv.Perm B.Weight where
  toFun w := ((Equiv.addRight (-z)).trans w.val.toEquiv).trans (Equiv.addRight z)
  map_one' := by
    ext x : 1
    change x + -z + z = x
    abel
  map_mul' u v := by
    ext x : 1
    change u.val (v.val (x + -z)) + z = u.val (v.val (x + -z) + z + -z) + z
    rw [add_neg_cancel_right]

theorem atWeight_apply (z : B.Weight) (w : R.weyl) (x : B.Weight) :
    R.atWeight z w x = w.val (x - z) + z := by
  rw [sub_eq_add_neg]
  rfl

theorem atWeight_injective (z : B.Weight) : Function.Injective (R.atWeight z) := by
  intro u v h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have ht := DFunLike.congr_fun h (x + z)
  rw [R.atWeight_apply, R.atWeight_apply, add_sub_cancel_right] at ht
  exact add_right_cancel ht

theorem through_mirror {z : B.Weight} {a : R.positive × ℤ} (hz : R.wallForm a z = 0) :
    R.atWeight z (R.reflection a.1) = R.mirror a := by
  ext x : 1
  rw [R.atWeight_apply, R.mirror_apply]
  change R.reflect a.1 (x - z) + z = _
  have he := sub_eq_zero.mp hz
  rw [R.reflect_apply, LinearMap.sub_apply, he, wallForm]
  abel

theorem through_integral (z : B.Weight) :
    Subgroup.closure (R.mirror '' {a | R.wallForm a z = 0}) ≤
      (R.integralGroup z).map (R.atWeight z) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a, h, rfl⟩
  have h0 : R.wallForm a z = 0 := h
  exact ⟨R.reflection a.1, Subgroup.subset_closure
    ⟨a.1, ⟨a.2, sub_eq_zero.mp h0⟩, rfl⟩, R.through_mirror h0⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
