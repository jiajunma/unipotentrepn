import CombUnipotent.CountingProof.FrameCocycle
import CombUnipotent.CountingProof.FrameSum

/-! # The square root on a direct sum of positive frames

Both signs are fixed at the contracted frame. The homotopy on the sum
restricts to the two homotopies of its summands, so there is no further
sign in the block homomorphism.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}
variable {b g : GroupLabel}

theorem frame_ext {X Y : Rect s} (hu : upper X = upper Y) (hl : lower X = lower Y) : X = Y := by
  ext i j
  cases i with
  | inl k => exact congrFun (congrFun hu k) j
  | inr k => exact congrFun (congrFun hl k) j

theorem sum_origin (b g : GroupLabel) :
    frameSum (origin b) (origin g) = origin (ambient false b g) := by
  apply Subtype.ext
  change matrixSum (pad (1 : Square b)) (pad (1 : Square g)) = pad 1
  apply frame_ext
  · rw [upper_sum, upper_pad, upper_pad, fromBlocks_one, submatrix_one_equiv, upper_pad]
  · rw [lower_sum, lower_pad, lower_pad, fromBlocks_zero, lower_pad]
    rfl

theorem shrink_sum (t : I) (X : Frame b) (Y : Frame g) :
    shrink t (frameSum X Y) = frameSum (shrink t X) (shrink t Y) := by
  apply Subtype.ext
  change shrinkMatrix t (matrixSum X.val Y.val) =
    matrixSum (shrinkMatrix t X.val) (shrinkMatrix t Y.val)
  have hu {s : GroupLabel} (A : Rect s) : upper (shrinkMatrix t A) = upper A := rfl
  have hl {s : GroupLabel} (A : Rect s) :
      lower (shrinkMatrix t A) = (t.val : ℂ) • lower A := rfl
  apply frame_ext
  · rw [hu, upper_sum, upper_sum, hu, hu]
  · rw [hl, lower_sum, lower_sum, hl, hl]
    change (((t.val : ℂ) • fromBlocks (lower X.val) 0 0 (lower Y.val)).submatrix
      (rows b g).symm (cols b g).symm) = _
    rw [fromBlocks_smul, smul_zero, smul_zero]

theorem factor_sum (a : group b) (d : group g) (X : Frame b) (Y : Frame g) :
    factor (merge false (by simp) (a, d)) (frameSum X Y) = factor a X * factor d Y := by
  rw [factor, move_sum, weight_sum, weight_sum, factor, factor, div_mul_div_comm]

theorem base_sum (a : group b) (d : group g) :
    base (merge false (by simp) (a, d)) = base a * base d := by
  unfold base
  rw [← sum_origin, factor_sum]

theorem ratio_sum (a : group b) (d : group g) (X : Frame b) (Y : Frame g) :
    ratio (merge false (by simp) (a, d)) (frameSum X Y) = ratio a X * ratio d Y := by
  rw [ratio, factor_sum, base_sum, ratio, ratio, div_mul_div_comm]

theorem root_sum (a : group b) (d : group g) (X : Frame b) (Y : Frame g) :
    root (merge false (by simp) (a, d)) (frameSum X Y) = root a X * root d Y := by
  refine lift_end _ _ (r := fun t ↦ pathRoot b (t, a, X) * pathRoot g (t, d, Y)) ?_ ?_ ?_
  · exact ((pathRoot_cont b).comp (continuous_id.prodMk continuous_const)).mul
      ((pathRoot_cont g).comp (continuous_id.prodMk continuous_const))
  · intro t
    rw [shrink_sum, ratio_sum, mul_pow, pathRoot_square, pathRoot_square]
  · rw [pathRoot_zero, pathRoot_zero, one_mul]

theorem multiplier_sum (a c : group b) (d e : group g) :
    multiplier (merge false (by simp) (a, d)) (merge false (by simp) (c, e)) =
      multiplier a c * multiplier d e := by
  unfold multiplier
  rw [← sum_origin, move_sum, root_sum]

end BMSZ.Counting.Metaplectic
