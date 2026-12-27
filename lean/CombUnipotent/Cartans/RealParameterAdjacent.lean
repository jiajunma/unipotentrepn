import CombUnipotent.Cartans.RealParameterRightFlip

/-! # The effect of a simple two-letter reflection on a transported chamber -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots OAI.Saxl
variable {m n : ℕ}

variable {I : Type} [DecidableEq I] (o : I ≃ Fin n)
  (q : SignedPerm I) (a b : I) (positive : Bool)

def adjacent := (o a).val + 1 = (o b).val

def lastPair := adjacent o a b ∧ (positive = true → (o b).val + 1 = n)

def simpleSwap : SignedPerm I :=
  if positive then plus a b else permute (Equiv.swap a b)

theorem simple_perm : (simpleSwap a b positive).π = Equiv.swap a b := by
  cases positive <;> simp [simpleSwap,plus,SignedPerm.flip]

theorem simple_preimage (i : I) :
    (q * simpleSwap a b positive).π.symm i = Equiv.swap a b (q.π.symm i) := by
  rw [mul_perm,simple_perm]
  rfl

def Opposite (x y i j : I) := (i = x ∧ j = y) ∨ (i = y ∧ j = x)

omit [DecidableEq I] in
theorem adjacent_ne (h : adjacent o a b) : a ≠ b := by
  unfold adjacent at h
  intro he
  rw [he] at h
  omega

theorem swap_order (h : adjacent o a b) {i j : I} (hn : ¬ Opposite a b i j) :
    o (Equiv.swap a b i) < o (Equiv.swap a b j) ↔ o i < o j := by
  unfold adjacent at h
  unfold Opposite at hn
  by_cases hi : i = a
  · subst i
    rw [Equiv.swap_apply_left]
    by_cases hj : j = a
    · simp [hj]
    have hj' : j ≠ b := fun hh ↦ hn (Or.inl ⟨rfl,hh⟩)
    rw [Equiv.swap_apply_of_ne_of_ne hj hj']
    have := o.injective.ne hj'
    omega
  by_cases hi' : i = b
  · subst i
    rw [Equiv.swap_apply_right]
    by_cases hj : j = b
    · simp [hj]
    have hj' : j ≠ a := fun hh ↦ hn (Or.inr ⟨rfl,hh⟩)
    rw [Equiv.swap_apply_of_ne_of_ne hj' hj]
    have := o.injective.ne hj
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  have := o.injective.ne hi
  by_cases hj : j = a
  · rw [hj,Equiv.swap_apply_left]
    omega
  by_cases hj' : j = b
  · rw [hj',Equiv.swap_apply_right]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hj hj']

theorem compare_order (h : adjacent o a b) {i j : I}
    (hn : ¬ Opposite (q.π a) (q.π b) i j) :
    before o (q * simpleSwap a b positive) i j ↔ before o q i j := by
  rw [before,before,simple_preimage,simple_preimage]
  apply swap_order o a b h
  simpa only [Opposite, Equiv.symm_apply_eq] using hn

theorem new_sign (h : a ≠ b) (i : I) :
    sign (unitSign (q * simpleSwap a b positive) i) =
      (if positive = true ∧ (q.π a = i ∨ q.π b = i) then -1 else 1) *
        sign (unitSign q i) := by
  obtain ⟨k,rfl⟩ := q.π.surjective i
  rw [sign,unitSign_val,mul_inv_rev,mul_sign,inv_sign,inv_sign,sign_image]
  simp only [simple_perm,Perm.inv_def,symm_swap,q.π.injective.eq_iff]
  cases positive
  · simp [simpleSwap]
  · by_cases ha : k = a
    · simp [ha,simpleSwap,plus,SignedPerm.flip,Ne.symm h]
    by_cases hb : k = b
    · simp [hb,simpleSwap,plus,SignedPerm.flip,h]
    simp [simpleSwap,plus,SignedPerm.flip,Equiv.swap_apply_of_ne_of_ne ha hb,
      ha,hb,Ne.symm ha,Ne.symm hb]

end BMSZ.Counting.CartanB.Langlands.Chamber
