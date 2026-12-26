import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Conjugacy to the inverse by a point stabilizer -/

noncomputable section

namespace BMSZ.Counting.Paired.Reversal
open Equiv

variable {I : Type*} (g : Perm I)

def base (x : I) : I := (Quotient.mk (Perm.SameCycle.setoid g) x).out

theorem related (x : I) : g.SameCycle (base g x) x :=
  @Quotient.exact _ (Perm.SameCycle.setoid g) _ _ (Quotient.out_eq _)

theorem base_eq {x y : I} (h : g.SameCycle x y) : base g x = base g y :=
  congrArg Quotient.out (@Quotient.sound _ (Perm.SameCycle.setoid g) _ _ h)

def reflect (x : I) := (g ^ (-(related g x).choose)) (base g x)

theorem neg_eq {x : I} {a b : ℤ} (h : (g^a) x = (g^b) x) :
    (g ^ (-a)) x = (g ^ (-b)) x := by
  apply (g^(a+b)).injective
  rw [← Perm.mul_apply,← Perm.mul_apply,← zpow_add,← zpow_add,
    show a+b + -a = b by omega,show a+b + -b = a by omega]
  exact h.symm

theorem reflect_eq {x y : I} {i : ℤ} (h : (g^i) (base g x) = y) :
    reflect g y = (g^(-i)) (base g x) := by
  have hh : g.SameCycle x y := (related g x).symm.trans ⟨i,h⟩
  have he := (related g y).choose_spec
  unfold reflect
  rw [base_eq g hh] at h ⊢
  exact neg_eq g (he.trans h.symm)

theorem twice (x : I) : reflect g (reflect g x) = x := by
  have h : (g ^ (-(related g x).choose)) (base g x) = reflect g x := rfl
  rw [reflect_eq g h,neg_neg]
  exact (related g x).choose_spec

def reversal : Perm I := ⟨reflect g,reflect g,twice g,twice g⟩

theorem conjugates : reversal g * g = g⁻¹ * reversal g := by
  apply Equiv.ext
  intro x
  let i := (related g x).choose
  have he : (g^(1+i)) (base g x) = g x := by
    rw [zpow_add,zpow_one,Perm.mul_apply,(related g x).choose_spec]
  change reflect g (g x) = g⁻¹ (reflect g x)
  rw [reflect_eq g he,show -(1+i) = -1 + -i by omega,zpow_add,zpow_neg_one]
  rfl

theorem fixed (a : I) : ∃ h : Perm I, h a = a ∧ h*g = g⁻¹*h := by
  obtain ⟨i,hi⟩ := (show g.SameCycle (reversal g a) a from
    (show g.SameCycle (base g a) (reversal g a) from
      ⟨-(related g a).choose,rfl⟩).symm.trans (related g a))
  refine ⟨g^i*reversal g,hi,?_⟩
  rw [mul_assoc,conjugates,← mul_assoc,← mul_assoc]
  congr 1
  rw [← zpow_neg_one,← zpow_add,← zpow_add,add_comm]

/-- Every element of Sₙ is conjugate to its inverse inside
the orbit of the point stabilizer Sₙ₋₁. -/
theorem by_stabilizer [DecidableEq I] (a : I) :
    ∃ h : Perm {x : I // x ≠ a}, Perm.ofSubtype h * g = g⁻¹ * Perm.ofSubtype h := by
  obtain ⟨t,ht,he⟩ := fixed g a
  have hp (x : I) : t x ≠ a ↔ x ≠ a := by
    rw [← ht,t.injective.ne_iff,ht]
  refine ⟨t.subtypePerm hp,?_⟩
  rw [Perm.ofSubtype_subtypePerm hp (by intro x hx h; subst x; exact hx ht)]
  exact he

end BMSZ.Counting.Paired.Reversal
