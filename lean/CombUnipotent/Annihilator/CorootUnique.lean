import CombUnipotent.Annihilator.RootLine

/-! # Uniqueness of a normalized coroot

The weight two argument applies at both ends of a root triple.
As a result the bracket of any two opposite root vectors is a
multiple of the specified coroot. The value two fixes that multiple.
-/

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem root_line (α : R.positive) {x y : D.L} (hx : B.HasRoot α.val x)
    (hy : B.HasRoot α.val y) : ∃ c : ℂ, y = c • x := by
  obtain ⟨e, f, he, hf, t⟩ := R.triple α
  obtain ⟨u, rfl⟩ := root_line_of_triple he hf t (R.pair _ α.prop) hx
  obtain ⟨v, rfl⟩ := root_line_of_triple he hf t (R.pair _ α.prop) hy
  have hu : u ≠ 0 := fun h ↦ hx.1 (by rw [h, zero_smul])
  exact ⟨v / u, by rw [smul_smul, div_mul_cancel₀ _ hu]⟩

theorem bracket_coroot (α : R.positive) {x y : D.L} (hx : B.HasRoot α.val x)
    (hy : B.HasRoot (-α.val) y) :
    ∃ c : ℂ, ⁅x,y⁆ = c • (R.coroot α.val).val := by
  obtain ⟨e, f, he, hf, t⟩ := R.triple α
  obtain ⟨u, rfl⟩ := root_line_of_triple he hf t (R.pair _ α.prop) hx
  have he' : B.HasRoot (- -α.val) e := by simpa only [neg_neg] using he
  have ht : (-α.val) (-R.coroot α.val) = 2 := by
    rw [LinearMap.neg_apply, map_neg, neg_neg, R.pair _ α.prop]
  obtain ⟨v,rfl⟩ := root_line_of_triple (H := -R.coroot α.val) hf he' t.symm ht hy
  exact ⟨u*v, by rw [smul_lie, lie_smul, t.lie_e_f, smul_smul]⟩

theorem coroot_unique (α : R.positive) {x y : D.L} {H : B.h}
    (hx : B.HasRoot α.val x) (hy : B.HasRoot (-α.val) y)
    (hxy : ⁅x,y⁆ = H.val) (ht : α.val H = 2) :
    H = R.coroot α.val := by
  obtain ⟨c, hc⟩ := R.bracket_coroot α hx hy
  have e : H = c • R.coroot α.val := Subtype.ext (hxy.symm.trans hc)
  rw [e, map_smul, smul_eq_mul, R.pair _ α.prop] at ht
  have h : c = 1 := by
    apply mul_right_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rwa [one_mul]
  rw [e, h, one_smul]

end BMSZ.Counting.Continuation.AV.Flag.Roots
