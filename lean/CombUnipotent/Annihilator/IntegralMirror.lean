import CombUnipotent.Annihilator.LinearMirror

/-! # Transport of the integral wall tests and their reflections -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable (μ : B.Weight)

theorem integral_mirror (a b : R.integralRoots μ) :
    ∃ (c : R.integralRoots μ) (t : ℝ), t ≠ 0 ∧
      (∀ x, R.realTest μ b (R.reflect a.val x) = t * R.realTest μ c x) ∧
      (R.reflect b.val).toEquiv * (R.reflect a.val).toEquiv =
        (R.reflect a.val).toEquiv * (R.reflect c.val).toEquiv := by
  obtain ⟨u,d,hd,hu,he⟩ := R.signed_reflection a.val b.val
  have hm : (d : ℂ) * (d : ℂ) = 1 := by exact_mod_cast hd
  have hne : d ≠ 0 := by intro e; rw [e] at hd; norm_num at hd
  have hi : R.integral μ u.val := by
    obtain ⟨i,hi⟩ := a.prop
    obtain ⟨j,hj⟩ := b.prop
    obtain ⟨k,hk⟩ := R.root_integer a.val b.val
    have ht := he μ
    rw [R.reflect_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hi,hj,hk] at ht
    refine ⟨d*(j-i*k),?_⟩
    rw [Int.cast_mul,Int.cast_sub,Int.cast_mul,ht,← mul_assoc,hm,one_mul]
  refine ⟨⟨u,hi⟩,d,by exact_mod_cast hne,?_,?_⟩
  · intro x
    simp only [realTest,he,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
      zero_mul,sub_zero]
  have hi' : R.reflect a.val u.val = (d : ℂ) • b.val.val := by
    have hh : u.val = (d : ℂ) • R.reflect a.val b.val.val := by
      rw [hu,smul_smul,hm,one_smul]
    rw [hh,map_smul]
    exact congrArg ((d : ℂ) • ·) ((R.reflect a.val).symm_apply_apply b.val.val)
  apply Equiv.ext
  intro x
  change R.reflect b.val (R.reflect a.val x) = R.reflect a.val (R.reflect u x)
  rw [R.reflect_apply b.val,he,R.reflect_apply u,map_sub,map_smul,hi',smul_smul,mul_comm]

theorem test_change (a b : R.integralRoots μ) :
    ∃ t : ℝ, ∀ x, R.realTest μ b (R.reflect a.val x) =
      R.realTest μ b x - t * R.realTest μ a x := by
  obtain ⟨m,hm⟩ := R.root_integer a.val b.val
  refine ⟨m,fun x ↦ ?_⟩
  rw [realTest,R.reflect_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hm,
    Complex.sub_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,mul_zero,sub_zero,mul_comm]
  rfl

theorem test_neg (a : R.integralRoots μ) (x : B.Weight) :
    R.realTest μ a (R.reflect a.val x) = -R.realTest μ a x := by
  have he : R.reflect a.val x (R.coroot a.val.val) = -x (R.coroot a.val.val) := by
    rw [R.reflect_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,R.pair _ a.val.prop]
    ring
  rw [realTest,he,Complex.neg_re]
  rfl

end Flag.Roots
end BMSZ.Counting.Continuation.AV
