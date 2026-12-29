import CombUnipotent.Annihilator.CartanProduct

/-! # Simultaneous transport of a root and its normalized coroot
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- The conjugate reflection and the reflection in its image root differ
by a shear. Finite order excludes a nonzero shear on the full dual. -/
theorem coroot_sign (a b c : R.positive) (d : ℂ) (hd : d * d = 1)
    (hb : R.reflect a b.val = d • c.val) (x : B.Weight) :
    R.reflect a x (R.coroot b.val) = d * x (R.coroot c.val) := by
  have hs (r : R.positive) : R.reflect r r.val = -r.val := by
    rw [R.reflect_apply, R.pair _ r.prop, two_smul]
    abel
  have hi (y : B.Weight) : R.reflect a (R.reflect a y) = y :=
    (R.reflect a).symm_apply_apply _
  let u := R.reflection a * R.reflection b * R.reflection a
  have hu (y : B.Weight) :
      u.val y = y - (R.reflect a y (R.coroot b.val) * d) • c.val := by
    change R.reflect a (R.reflect b (R.reflect a y)) = _
    rw [R.reflect_apply b, map_sub, map_smul, hi, hb, smul_smul]
  have ht : u.val c.val = -c.val := by
    have hc : c.val = d • R.reflect a b.val := by rw [hb, smul_smul, hd, one_smul]
    rw [hc, map_smul]
    change d • R.reflect a (R.reflect b (R.reflect a (R.reflect a b.val))) = _
    rw [hi, hs, map_neg, smul_neg]
  let w := R.reflection c * u
  have hw : w.val c.val = c.val := by
    change R.reflect c (u.val c.val) = _
    rw [ht, map_neg, hs, neg_neg]
  let e := R.reflect a x (R.coroot b.val) * d - x (R.coroot c.val)
  have he : e • c.val = 0 := by
    apply R.fixed_displacement w x
    · change R.reflect c (u.val x) = _
      rw [hu, map_sub, map_smul, hs, smul_neg, sub_neg_eq_add, R.reflect_apply]
      dsimp [e]
      rw [sub_smul]
      abel
    · rw [map_smul, hw]
  have hne := ((R.complete c.val).mp c.prop).1
  have hm := sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hne)
  rw [← hm, ← mul_assoc, mul_comm d, mul_assoc, hd, mul_one]

theorem signed_reflection (a b : R.positive) :
    ∃ (c : R.positive) (d : ℤ), d * d = 1 ∧ R.reflect a b.val = (d : ℂ) • c.val ∧
      ∀ x : B.Weight, R.reflect a x (R.coroot b.val) = d * x (R.coroot c.val) := by
  suffices aux : ∃ (c : R.positive) (d : ℤ), d * d = 1 ∧
      R.reflect a b.val = (d : ℂ) • c.val by
    obtain ⟨c, d, hd, hb⟩ := aux
    exact ⟨c, d, hd, hb, R.coroot_sign a b c d (by exact_mod_cast hd) hb⟩
  rcases R.root_images (R.reflection a) b with h | h
  · exact ⟨⟨_, h⟩, 1, by decide, by rw [Int.cast_one, one_smul]; rfl⟩
  · refine ⟨⟨_, h⟩, -1, by decide, ?_⟩
    rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_neg]
    rfl

end BMSZ.Counting.Continuation.AV.Flag.Roots
