import CombUnipotent.Annihilator.SignedReflection

/-! # Integral transport for either sign of a reflected root
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem integral_reflected (lam : B.Weight) (a b c : R.positive)
    (ha : R.integral lam a.val) (hb : R.integral lam b.val)
    (hs : R.reflect a b.val = c.val ∨ R.reflect a b.val = -c.val) :
    R.integral lam c.val := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := R.root_integer a b
  have h : R.reflect a lam (R.coroot b.val) = ((j-i*k : ℤ) : ℂ) := by
    rw [R.reflect_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      hi,hj,hk,Int.cast_sub,Int.cast_mul]
  rcases hs with he | he
  · rw [R.coroot_sign a b c 1 (by norm_num) (by rw [he,one_smul]),one_mul] at h
    exact ⟨_,h⟩
  rw [R.coroot_sign a b c (-1) (by norm_num) (by rw [he,neg_smul,one_smul]),neg_one_mul] at h
  exact ⟨-(j-i*k),by rw [Int.cast_neg,← h,neg_neg]⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
