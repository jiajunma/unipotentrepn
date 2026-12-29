import CombUnipotent.Annihilator.IsolatingWeight

/-! # Move the Weyl element to the other weight
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl]

theorem distance_back (p z : B.Weight) (w : R.weyl) :
  R.pairing ((w⁻¹).val z - p) ((w⁻¹).val z - p) = R.pairing (z - w.val p) (z - w.val p) := by
  have hw : w.val ((w⁻¹).val z) = z := by
    change (w * w⁻¹).val z = z
    rw [mul_inv_cancel] <;> rfl
  rw [← R.pairing_inv _ _ w, map_sub, hw]

end BMSZ.Counting.Continuation.AV.Flag.Roots
