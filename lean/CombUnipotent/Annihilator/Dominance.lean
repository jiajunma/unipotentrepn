import CombUnipotent.Annihilator.Programs

/-! # Finding a dominant representative in each orbit -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Classical

namespace Flag.Roots
variable {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl]

/-- Average a positive semidefinite form over the Weyl group. It is
positive on each individual root, which suffices in the reductive case. -/
def pairing (x y : B.Weight) : ℝ :=
  ∑ w : R.weyl, ∑ α ∈ R.positive,
    (w.val x (R.coroot α)).re * (w.val y (R.coroot α)).re

theorem pairing_pos (α : R.positive) : 0 < R.pairing α.val α.val := by
  apply Finset.sum_pos'
  · intro w _
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  refine ⟨1,Finset.mem_univ _,?_⟩
  apply Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
  refine ⟨α.val,α.prop,?_⟩
  change 0 < (α.val (R.coroot α.val)).re * (α.val (R.coroot α.val)).re
  rw [R.pair _ α.prop]
  norm_num

theorem pairing_inv (x y : B.Weight) (s : R.weyl) :
    R.pairing (s.val x) (s.val y) = R.pairing x y :=
  Fintype.sum_equiv (Equiv.mulRight s) _ _ fun _ ↦ rfl

theorem pairing_sub (x y z : B.Weight) (n : ℤ) :
    R.pairing (x - (n : ℂ) • z) y = R.pairing x y - n * R.pairing z y := by
  simp only [pairing,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,Complex.intCast_im,Complex.intCast_re,zero_mul,sub_zero,
    sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem pairing_neg (x y : B.Weight) : R.pairing x (-y) = -R.pairing x y := by
  simp [pairing,Finset.sum_neg_distrib]

theorem pairing_reflect (q : B.Weight) (α : R.positive) (n : ℤ)
    (he : q (R.coroot α.val) = (n : ℂ)) :
    2 * R.pairing q α.val = n * R.pairing α.val α.val := by
  have h := R.pairing_inv q α.val (R.reflection α)
  change R.pairing (R.reflect α q) (R.reflect α α.val) = _ at h
  rw [R.reflect_apply,R.reflect_apply,R.pair _ α.prop,two_smul,
    show α.val - (α.val + α.val) = -α.val by abel,he,R.pairing_neg,R.pairing_sub] at h
  linarith

theorem pairing_comm (x y : B.Weight) : R.pairing x y = R.pairing y x := by
  simp only [pairing,mul_comm]

theorem pairing_dom {q : B.Weight} (hi : q ∈ R.weightGroup) (hr : R.RegularWeight q)
    (hd : R.DominantWeight q) (α : R.positive) : 0 < R.pairing α.val q := by
  obtain ⟨n,he⟩ := hi _ α.prop
  have hn : 0 < n := by
    cases n with
    | ofNat n =>
      cases n with
      | zero => exact (hr _ α.prop (by simpa using he)).elim
      | succ n =>
        change 0 < ((n+1 : ℕ) : ℤ)
        exact_mod_cast Nat.succ_pos n
    | negSucc n => exact (hd _ α.prop n (by simpa using he)).elim
  rw [R.pairing_comm]
  have hm := mul_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn) (R.pairing_pos α)
  linarith [R.pairing_reflect q α n he]

end Flag.Roots

/-- Even for nonreal parameters, maximize the real pairing with a
regular integral dominant direction. Only negative integral coroot
pairings need to be ruled out. -/
theorem RootGeometry.hasDominant {D : LieData} {B : Flag D} {R : B.Roots}
    (h : RootGeometry R) (Q : R.Lattice) : HasDominant R := by
  have := h.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  obtain ⟨q,hq,hr,hd⟩ := h.dominant 0
  rw [zero_add] at hr hd
  intro ν
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ
    (fun w : R.weyl ↦ R.pairing (w.val ν) q) Finset.univ_nonempty
  refine ⟨w,fun α hα n he ↦ ?_⟩
  let a : R.positive := ⟨α,hα⟩
  specialize hw (R.reflection a * w) (Finset.mem_univ _)
  change R.pairing (R.reflect a (w.val ν)) q ≤ R.pairing (w.val ν) q at hw
  have hn : w.val ν (R.coroot a.val) = ((-((n:ℤ) + 1) : ℤ) : ℂ) := by simpa [a] using he
  rw [R.reflect_apply,hn,R.pairing_sub] at hw
  have hp := R.pairing_dom (Q.integral (Q.roots hq)) hr hd a
  have hn' : (((-((n:ℤ) + 1) : ℤ) : ℝ)) < 0 := by norm_cast; omega
  linarith [mul_neg_of_neg_of_pos hn' hp]


end BMSZ.Counting.Continuation.AV
