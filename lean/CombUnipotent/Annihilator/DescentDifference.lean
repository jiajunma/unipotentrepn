import CombUnipotent.Annihilator.DescentCartan
import CombUnipotent.Annihilator.DescentIntegral
import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.PositiveBracket

/-! # Subtracting a simple integral root inside the actual subsystem
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem integral_image_sign (lam : B.Weight) (a b : R.positive)
    (ha : R.integral lam a.val) (hb : R.integral lam b.val) :
    ∃ c : R.positive, R.integral lam c.val ∧
      (R.reflect a b.val = c.val ∨ R.reflect a b.val = -c.val) := by
  have h : R.reflect a b.val ∈ R.positive ∨ -R.reflect a b.val ∈ R.positive :=
    R.root_images (R.reflection a) b
  rcases h with h | h
  · exact ⟨⟨_,h⟩,R.integral_reflected lam a b _ ha hb (.inl rfl),.inl rfl⟩
  exact ⟨⟨_,h⟩,R.integral_reflected lam a b _ ha hb (.inr (neg_neg _).symm),.inr (neg_neg _).symm⟩

theorem integral_difference (lam : B.Weight) (a b : R.positive)
    (ha : R.simpleIntegral lam a) (hb : R.integral lam b.val) (hne : b ≠ a)
    (hp : 0 < (b.val (R.coroot a.val)).re) :
    ∃ c : R.positive, R.integral lam c.val ∧ c.val = b.val - a.val ∧ c ≠ a := by
  have ht : ∃ c : R.positive, R.integral lam c.val ∧
      (b.val - a.val = c.val ∨ b.val - a.val = -c.val) := by
    rcases R.acute_unit a b hne hp with h | h
    · have h' : R.reflect a b.val = b.val - a.val := by rw [R.reflect_apply,h,one_smul]
      obtain ⟨c,hc,he⟩ := R.integral_image_sign lam a b ha.1 hb
      rw [h'] at he
      exact ⟨c,hc,he⟩
    have h' : R.reflect b a.val = a.val - b.val := by rw [R.reflect_apply,h,one_smul]
    obtain ⟨c,hc,he⟩ := R.integral_image_sign lam b a hb ha.1
    refine ⟨c,hc,?_⟩
    rw [h'] at he
    rw [← neg_sub a.val b.val]
    rcases he with he | he
    · right; rw [he]
    left; rw [he,neg_neg]
  obtain ⟨c,hc,h⟩ := ht
  rcases h with h | h
  · refine ⟨c,hc,h.symm,?_⟩
    intro e
    have h' : b.val = a.val + a.val := sub_eq_iff_eq_add.mp (h.trans (congrArg Subtype.val e))
    exact R.no_double a (h' ▸ b.prop)
  exfalso
  apply ha.2
  refine ⟨b,c,hb,hc,?_⟩
  rw [← neg_neg c.val,← h]
  abel

end BMSZ.Counting.Continuation.AV.Flag.Roots
