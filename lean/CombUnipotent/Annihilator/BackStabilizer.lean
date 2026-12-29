import CombUnipotent.Annihilator.BackSymmetry
import CombUnipotent.Annihilator.BackDistance
import CombUnipotent.Annihilator.BackComponent

/-! # A returning weight fixes the singular point
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl]

theorem back_fixes {p z : B.Weight} (hi : z - p ∈ R.weightGroup)
    (hr : R.RegularWeight p) (hd : R.DominantWeight p) (hn : R.DominantWeight z)
    (w : R.weyl) (hm : w.val p - z - (p - z) ∈ R.rootLattice)
    (hle : R.pairing (w.val p - z) (w.val p - z) ≤ R.pairing (p - z) (p - z)) :
    w.val z = z := by
  have he : (w⁻¹).val z = z := by
    by_contra hne
    apply (R.nearest hi hr hd hn w⁻¹ (R.back_component p z w hm) hne).not_ge
    rw [R.distance_back, R.distance_symm z (w.val p), R.distance_symm z p]
    exact hle
  have e : w.val ((w⁻¹).val z) = z := by
    change (w * w⁻¹).val z = z
    rw [mul_inv_cancel] <;> rfl
  rwa [he] at e

end BMSZ.Counting.Continuation.AV.Flag.Roots
