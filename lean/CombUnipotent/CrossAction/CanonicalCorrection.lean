import CombUnipotent.CrossAction.CanonicalTensor

/-! # The negative part and a simultaneous correction at one length -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open LaurentPolynomial (invert)

def negativePart (p : Ring) : Ring :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter fun n ↦ n < 0)

theorem neg_coeff (p : Ring) (n : ℤ) :
    (negativePart p).coeff n = if n < 0 then p.coeff n else 0 := by
  simp [negativePart,Finsupp.filter_apply]

theorem neg_part (p : Ring) : Negative (negativePart p) :=
  fun n hn ↦ by rw [neg_coeff,ite_eq_right (not_lt.mpr hn)]

/-- Anti-invariance gives the constant coefficient as well as the
relation between each pair of opposite powers. -/
theorem reconstruct {p : Ring} (h : invert p = -p) :
    negativePart p - invert (negativePart p) = p := by
  ext n
  have he : p.coeff (-n) = -p.coeff n := by
    rw [← LaurentPolynomial.invert_apply,h]
    simp
  simp only [AddMonoidAlgebra.coeff_sub,sub_apply,LaurentPolynomial.invert_apply,neg_coeff,he]
  by_cases e : n = 0
  · subst n
    simp only [neg_zero] at he
    split_ifs <;> omega
  split_ifs <;> omega

namespace Table
variable {A : Type} [Fintype A] (b : Table A)

def defect (x : A → Ring) := b.bar x - x

def correction (n : ℕ) (x : A → Ring) (i : A) :=
  if b.rank i = n then negativePart (b.defect x i) else 0

def Above (n : ℕ) (x : A → Ring) := ∀ i, n ≤ b.rank i → b.defect x i = 0

theorem skew (hi : Function.Involutive b.bar) (x : A → Ring) :
    b.bar (b.defect x) = -b.defect x := by
  rw [defect,b.bar_sub,hi,neg_sub]

theorem add (x y : A → Ring) : b.bar (x+y) = b.bar x + b.bar y := by
  ext j : 1
  simp only [bar,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem correction_negative (n : ℕ) (x : A → Ring) (i : A) : Negative (b.correction n x i) := by
  unfold correction
  split
  · exact neg_part _
  exact Negative.zero

theorem step (hi : Function.Involutive b.bar) (n : ℕ) (x : A → Ring)
    (hx : b.Above (n+1) x) : b.Above n (x + b.correction n x) := by
  intro i h
  have ha : ∀ j, b.defect x j ≠ 0 → b.rank j ≤ n := by
    intro j hj
    exact Nat.le_of_not_gt (fun hn ↦ hj (hx j hn))
  have ht := b.top (x := b.correction n x) (i := i) (fun j hj ↦ by
    by_cases e : b.rank j = n
    · exact e.trans_le h
    exact (hj (by simp [correction,e])).elim)
  rw [defect,b.add,Pi.sub_apply,Pi.add_apply,Pi.add_apply,ht]
  by_cases e : b.rank i = n
  · have hs := b.top (x := b.defect x) (i := i) (fun j hj ↦ le_trans (ha j hj) h)
    rw [b.skew hi,Pi.neg_apply] at hs
    have he := reconstruct hs.symm
    rw [correction,ite_eq_left e,sub_eq_zero,add_comm (x i),← sub_eq_sub_iff_add_eq_add]
    exact he.symm
  have hz := hx i (by omega)
  simp only [defect,Pi.sub_apply] at hz
  simp [correction,e,hz]

end Table

end Canonical

end BMSZ.Counting.CrossAction
