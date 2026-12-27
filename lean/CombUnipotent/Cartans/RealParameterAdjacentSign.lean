import CombUnipotent.Cartans.RealParameterAdjacent

/-! # Directions changed by a simple pair reflection -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots OAI.Saxl
variable {m n : ℕ}

variable {I : Type} [DecidableEq I] (o : I ≃ Fin n)
  (q : SignedPerm I) (a b : I) (positive : Bool)

omit [DecidableEq I] in
theorem opposite_symm {i j : I} (h : ¬ Opposite a b i j) : ¬ Opposite a b j i := by
  rintro (⟨ha,hb⟩|⟨hb,ha⟩)
  · exact h (Or.inr ⟨hb,ha⟩)
  · exact h (Or.inl ⟨ha,hb⟩)

theorem early_unchanged (h : lastPair o a b positive) {i j : I}
    (hn : ¬ Opposite (q.π a) (q.π b) i j) (he : before o q i j) :
    sign (unitSign (q * simpleSwap a b positive) i) = sign (unitSign q i) := by
  rw [new_sign q a b positive (adjacent_ne o a b h.1)]
  rw [ite_eq_right, one_mul]
  rintro ⟨hp,ha|hb⟩
  · have hj : q.π.symm j ≠ b := fun hx ↦ hn (Or.inl ⟨ha.symm,q.π.symm_apply_eq.mp hx⟩)
    have hh := o.injective.ne hj
    rw [before, ← ha, symm_apply_apply] at he
    have ht := h.2 hp
    have hd : (o a).val + 1 = (o b).val := h.1
    omega
  · rw [before, ← hb, symm_apply_apply] at he
    have ht := h.2 hp
    omega

theorem sum_unchanged (h : lastPair o a b positive) {i j : I} (hne : i ≠ j)
    (hn : ¬ Opposite (q.π a) (q.π b) i j) :
    sign (direction o (q * simpleSwap a b positive) true i j) =
      sign (direction o q true i j) := by
  simp only [direction,compare_order o q a b positive h.1 hn,↓reduceIte]
  split
  · next he => exact early_unchanged o q a b positive h hn he
  · next he =>
    apply early_unchanged o q a b positive h (opposite_symm _ _ hn)
    exact lt_of_le_of_ne (le_of_not_gt he) (o.injective.ne (q.π.symm.injective.ne hne.symm))

def rootCoefficient : ℂ := (if positive then 1 else -1) * q.ε a * q.ε b

omit [DecidableEq I] in
theorem coefficient_sq : rootCoefficient q a b positive * rootCoefficient q a b positive = 1 := by
  rw [rootCoefficient,mul_mul_mul_comm,q.sq,mul_one,mul_mul_mul_comm,q.sq]
  cases positive <;> simp

theorem sum_changed (h : adjacent o a b) :
    sign (direction o (q * simpleSwap a b positive) true (q.π a) (q.π b)) *
      sign (direction o q true (q.π a) (q.π b)) = -rootCoefficient q a b positive := by
  have ho : o a < o b := by unfold adjacent at h; omega
  simp only [direction,before,simple_preimage,symm_apply_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_right,ho,ho.not_gt,↓reduceIte]
  rw [new_sign q a b positive (adjacent_ne o a b h),sign_image,sign_image,rootCoefficient]
  cases positive <;> simp [mul_comm]

end BMSZ.Counting.CartanB.Langlands.Chamber
