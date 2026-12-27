import CombUnipotent.Cayley.Scalar

/-! # From the unit shift to the monomial basis of the binary forms -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {n : ℕ}

def bin (j : Fin (n+1)) : Std n := slot j 1

theorem bin_eq (j : Fin (n+1)) : bin j = Pi.single j 1 := rfl

theorem bin_apply (i j : Fin (n+1)) : bin j i = if i = j then 1 else 0 := by
  simp [bin_eq,Pi.single_apply]

theorem expand (u : Std n) : (∑ j, u j • bin j) = u := by
  ext i
  simp [Finset.sum_apply,bin_apply]

theorem first_zero (n : ℕ) : shift n (bin 0) = 0 := first _

theorem shift_bin (i : Fin n) : shift n (bin i.succ) = bin i.castSucc := lower i _

theorem lower_bin (i : Fin n) :
    lowering n (bin i.castSucc) = factor i • bin i.succ := by
  ext j
  cases j using Fin.cases
  · simp [bin_apply,(Fin.succ_ne_zero i).symm]
  · next j =>
    by_cases h : j = i
    · subst j
      simp [bin_apply]
    · simp [bin_apply,h]

theorem factor_ne (i : Fin n) : factor i ≠ 0 := by
  rw [factor]
  exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i.val)
    (sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt i.isLt)))

/-- X^(n-j)Y^j. The unit shift uses this vector divided by j!. -/
def monomial (j : Fin (n+1)) := (j.val.factorial : ℂ) • bin j

theorem shift_monomial (i : Fin n) :
    shift n (monomial i.succ) = (i.val+1 : ℂ) • monomial i.castSucc := by
  rw [monomial,monomial,map_smul,shift_bin,Fin.val_succ,Fin.val_castSucc,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,smul_smul]

theorem lower_monomial (i : Fin n) :
    lowering n (monomial i.castSucc) = ((n:ℂ)-i.val) • monomial i.succ := by
  rw [monomial,monomial,map_smul,lower_bin,Fin.val_castSucc,Fin.val_succ,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,smul_smul,smul_smul,factor]
  congr 1
  ring

theorem monomial_real (j : Fin (n+1)) : (space n).J (monomial j) = monomial j := by
  ext k
  by_cases h : k = j <;> simp [real_apply,monomial,bin_apply,h]

theorem monomial_cartan (j : Fin (n+1)) :
    (space n).L (monomial j) = weight j.rev • monomial j.rev := by
  ext k
  by_cases h : k = j.rev
  · subst k
    simp only [L_apply,monomial,Pi.smul_apply,smul_eq_mul,Fin.rev_rev,bin_apply,
      ite_true,mul_one,Block.coef,Block.ratio,ofReal_div,ofReal_natCast]
    have hn : (j.val.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  · have hk : k.rev ≠ j := fun he ↦ h (by rw [← he,Fin.rev_rev])
    simp [L_apply,monomial,bin_apply,h,hk]

theorem rotate_monomial (j : Fin (n+1)) :
    (space n).L (monomial j) =
      ((-1:ℂ)^(n/2) * (-1)^(n-j.val)) • monomial j.rev := by
  rw [monomial_cartan,weight,Fin.val_rev,show n+1-(j.val+1) = n-j.val by omega]

theorem paired (i : Fin (n+1)) (v : Std n) :
    (space n).B (bin i) v = weight i * v i.rev := by
  rw [B_apply,Finset.sum_eq_single i]
  · simp [bin_apply]
  · intro j _ hj
    simp [bin_apply,hj]
  · simp

theorem antidiagonal (i : Fin (n+1)) :
    (space n).B (monomial i) (monomial i.rev) =
      (i.val.factorial : ℂ) * i.rev.val.factorial * weight i := by
  rw [monomial,monomial,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,
    paired,bin_apply,ite_eq_left rfl,mul_one]
  ring

end St

end BMSZ.Cayley
