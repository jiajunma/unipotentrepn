import CombUnipotent.Annihilator.SimpleDifference
import CombUnipotent.Annihilator.ReflectionSum
import CombUnipotent.Annihilator.ChamberDirection

/-! # A simple reflection reverses exactly one positive root -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem reflect_self (a : R.positive) : R.reflect a a.val = -a.val := by
  rw [R.reflect_apply,R.pair _ a.prop,two_smul]
  abel

theorem reflected_positive_pair (a b : R.positive)
    (h : -R.reflect a b.val ∈ R.positive) :
    0 < (b.val (R.coroot a.val)).re := by
  obtain ⟨H,he⟩ := R.positive_cartan
  have hb := he b
  have hc : 1 ≤ ((-R.reflect a b.val) H).re := he ⟨_,h⟩
  obtain ⟨m,hm⟩ := R.root_integer b a
  rw [R.reflect_apply,LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,hm,Complex.neg_re,Complex.sub_re,Complex.mul_re,Complex.intCast_im,
    zero_mul,sub_zero] at hc
  rw [hm]
  by_contra! hn
  have ha : 0 ≤ (a.val H).re := le_trans zero_le_one (he a)
  linarith [mul_nonpos_of_nonpos_of_nonneg hn ha]

theorem simple_reverses (a : R.simples) (b : R.positive)
    (h : -R.reflect a.val b.val ∈ R.positive) : b = a.val := by
  by_contra hn
  obtain ⟨H,he⟩ := R.positive_cartan
  let S := Finset.univ.filter fun x : R.positive ↦ x ≠ a.val ∧
    -R.reflect a.val x.val ∈ R.positive
  have hb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,h⟩
  obtain ⟨x,hx,hm⟩ := Finset.exists_min_image S (fun x ↦ (x.val H).re) ⟨b,hb⟩
  obtain ⟨hne,hs⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨c,hc,hne'⟩ := R.simple_difference a x hne (R.reflected_positive_pair _ _ hs)
  have hneg : -R.reflect a.val c.val ∈ R.positive := by
    have hi : R.reflect a.val c.val ∈ R.positive ∨ -R.reflect a.val c.val ∈ R.positive :=
      R.root_images (R.reflection a.val) c
    apply hi.resolve_left
    intro hp
    apply R.not_split a ⟨_,hs⟩ ⟨_,hp⟩
    change a.val.val = -R.reflect a.val x.val + R.reflect a.val c.val
    rw [hc,map_sub,R.reflect_self]
    abel
  have hl := hm c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne',hneg⟩)
  rw [hc,LinearMap.sub_apply,Complex.sub_re] at hl
  linarith [he a.val]

theorem simple_preserves (a : R.simples) (b : R.positive) (hne : b ≠ a.val) :
    R.reflect a.val b.val ∈ R.positive :=
  (R.root_images (R.reflection a.val) b).resolve_right fun h ↦ hne (R.simple_reverses a b h)

theorem simple_rho (a : R.simples) : R.rho (R.coroot a.val.val) = 1 := by
  have h : R.positive.filter (fun b ↦ -R.reflect a.val b ∈ R.positive) = {a.val.val} := by
    ext b
    rw [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hb,hn⟩
      exact congrArg Subtype.val (R.simple_reverses a ⟨b,hb⟩ hn)
    rintro rfl
    rw [R.reflect_self,neg_neg]
    exact ⟨a.val.prop,a.val.prop⟩
  have hs := R.reflection_sum a.val
  rw [h,Finset.sum_singleton,R.reflect_apply,sub_sub_cancel,← Nat.cast_smul_eq_nsmul ℂ] at hs
  have he := smul_left_injective ℂ ((R.complete _).mp a.val.prop).1 hs
  rw [rho,LinearMap.smul_apply,he,smul_eq_mul]
  norm_num

end Flag.Roots
end BMSZ.Counting.Continuation.AV
