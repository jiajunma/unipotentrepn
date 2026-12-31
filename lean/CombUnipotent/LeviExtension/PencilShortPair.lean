import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Opposite S-eigenvectors pair to zero when d equals one -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (x y : V)

/-- Opposite S-eigenvectors pair to zero when d equals one. -/
theorem pencil_short_pair {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V} (x y : V) (hd : Q.d = 1) (hx : Q.S x = x) (hy : Q.S y = -y) : Q.B x y = 0 := by
  have h := Q.B_S x y
  rw [hx, hy, map_neg, hd, one_mul] at h
  have h' : (2 : ℂ) * Q.B x y = 0 := by
    rw [two_mul]
    calc
      Q.B x y + Q.B x y = -Q.B x y + Q.B x y := by rw [h]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h').resolve_left (by norm_num : (2 : ℂ) ≠ 0)

end BMSZ.Theory.LeviExtension.Effective
