import CombUnipotent.Annihilator.DescentDifference

/-! # A simple reflection of the integral subsystem reverses just its defining positive root
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem integral_reverses (lam : B.Weight) (a b : R.positive)
    (ha : R.simpleIntegral lam a) (hb : R.integral lam b.val)
    (h : -R.reflect a b.val ∈ R.positive) : b = a := by
  by_contra hn
  obtain ⟨H,he⟩ := R.positive_cartan
  let S := Finset.univ.filter fun x : R.positive ↦ x ≠ a ∧ R.integral lam x.val ∧
    -R.reflect a x.val ∈ R.positive
  have hm : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,hb,h⟩
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image S (fun x ↦ (x.val H).re) ⟨b,hm⟩
  obtain ⟨hx',hi,hs⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨c,hci,hc,hne⟩ :=
    R.integral_difference lam a x ha hi hx' (R.reflected_positive_pair _ _ hs)
  have hneg : -R.reflect a c.val ∈ R.positive := by
    have hsign : R.reflect a c.val ∈ R.positive ∨ -R.reflect a c.val ∈ R.positive :=
      R.root_images (R.reflection a) c
    apply hsign.resolve_left
    intro hp
    apply ha.2
    refine ⟨⟨_,hs⟩,⟨_,hp⟩,R.integral_reflected lam a x _ ha.1 hi (.inr (neg_neg _).symm),
      R.integral_reflected lam a c _ ha.1 hci (.inl rfl),?_⟩
    change a.val = -R.reflect a x.val + R.reflect a c.val
    rw [hc,map_sub,R.reflect_self]
    abel
  have hl := hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,hci,hneg⟩)
  rw [hc,LinearMap.sub_apply,Complex.sub_re] at hl
  linarith [he a]

theorem integral_positive (lam : B.Weight) (a b : R.positive)
    (ha : R.simpleIntegral lam a) (hb : R.integral lam b.val) (hne : b ≠ a) :
    R.reflect a b.val ∈ R.positive :=
  (R.root_images (R.reflection a) b).resolve_right
    fun h ↦ hne (R.integral_reverses lam a b ha hb h)

end BMSZ.Counting.Continuation.AV.Flag.Roots
