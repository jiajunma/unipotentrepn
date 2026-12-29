import CombUnipotent.Annihilator.IntegralMaximum
import CombUnipotent.Annihilator.Generators

/-! # Comparing squared lengths without choosing a positive form on the centre -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable [Fintype R.weyl] {μ ν : B.Weight}
variable {Q : R.Lattice}


theorem pairing_diff (x y z : B.Weight) :
    R.pairing (x-y) z = R.pairing x z - R.pairing y z := by
  rw [sub_eq_add_neg,R.pairing_add,R.pairing_neg_left,sub_eq_add_neg]

theorem pairing_square (x y : B.Weight) :
    R.pairing (x-y) (x-y) = R.pairing x x + R.pairing y y - 2 * R.pairing y x := by
  rw [R.pairing_diff,R.pairing_comm x,R.pairing_comm y,R.pairing_diff,R.pairing_diff,
    R.pairing_comm x y]
  ring

theorem nearest (hi : ν - μ ∈ R.weightGroup)
    (hr : R.RegularWeight μ) (hd : R.DominantWeight μ) (hn : R.DominantWeight ν)
    (w : R.weyl) (hw : w ∈ R.integralGroup μ) (hne : w.val ν ≠ ν) :
    R.pairing (ν-μ) (ν-μ) < R.pairing (w.val ν-μ) (w.val ν-μ) := by
  rw [R.pairing_square,R.pairing_square,R.pairing_inv]
  linarith [R.orbit_pairing hi hr hd hn w hw hne]

theorem dominant_sum (hi : μ ∈ R.weightGroup) (hd : R.DominantWeight μ)
    (l : List R.positive) : 0 ≤ R.pairing (l.map Subtype.val).sum μ := by
  induction l with
  | nil => simp [pairing]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,R.pairing_add]
    exact add_nonneg (R.pairing_natural a (hi _ a.prop) hd).1 ih

/-- Among dominant integral weights, subtracting positive roots cannot
increase the averaged square. -/
theorem dominant_square (hi : μ ∈ R.weightGroup) (hd : R.DominantWeight μ)
    (hi' : ν ∈ R.weightGroup) (hd' : R.DominantWeight ν) (l : List R.positive)
    (he : ν + (l.map Subtype.val).sum = μ) :
    R.pairing ν ν ≤ R.pairing μ μ := by
  have ha : (l.map Subtype.val).sum = μ - ν := by rw [← he,add_sub_cancel_left]
  have hx := R.dominant_sum hi hd l
  have hy := R.dominant_sum hi' hd' l
  rw [ha,R.pairing_diff] at hx hy
  rw [R.pairing_comm μ ν] at hy
  linarith

end Flag.Roots
end BMSZ.Counting.Continuation.AV
