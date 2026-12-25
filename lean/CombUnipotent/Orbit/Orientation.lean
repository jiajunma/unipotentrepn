import CombUnipotent.Orbit.SpecialFlags

/-! # The top pairing in Counting (6.4)–(6.7) and (6.13)

Reverse the order of the second list in the determinant. In dimension
m the resulting factor is (-1)^(m/2), with integer division.
-/

noncomputable section

namespace BMSZ.Orbit.Orientation
open Matrix

abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def anti (m : ℕ) : Square m := .of fun i j ↦ if i.rev = j then 1 else 0

/-- Pairing of two top wedges evaluated on the matrix of pairings. -/
def top {m : ℕ} (M : Square m) : ℂ := (M.submatrix id Fin.rev).det

theorem anti_step (m : ℕ) :
    (anti (m+1)).det = (-1)^m * (anti m).det := by
  have h : (anti (m+1)).submatrix Fin.succ (Fin.last m).succAbove = anti m := by
    ext i j
    simp [anti,Fin.rev_succ,Fin.succAbove_last]
  rw [det_succ_row_zero,Finset.sum_eq_single (Fin.last m),h]
  · simp [anti]
  · intro j _ hj; simp [anti,Ne.symm hj]
  · simp

theorem anti_det (m : ℕ) : (anti m).det = (-1)^(m/2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [anti_step,ih,← pow_add]
    rcases Nat.even_or_odd m with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [show t+t+(t+t)/2 = 2*t + (t+t+1)/2 by omega,pow_add,pow_mul]
      norm_num
    · rw [show 2*t+1+(2*t+1)/2 = 2*t + (2*t+1+1)/2 by omega,pow_add,pow_mul]
      norm_num

theorem reverse_factor {m : ℕ} (M : Square m) : top M = (-1)^(m/2) * M.det := by
  have h : (1 : Square m).submatrix id Fin.rev = anti m := by
    ext i j; simp [anti,Matrix.one_apply,Fin.rev_eq_iff]
  have hh := det_permute' (Fin.revPerm (n := m)) (1 : Square m)
  change ((1 : Square m).submatrix id Fin.rev).det = _ at hh
  rw [h,anti_det,det_one,mul_one] at hh
  rw [hh]
  exact det_permute' Fin.revPerm M

/-- In the printed pairing (6.4), the basis in (6.7) has norm -1
for every odd rank. -/
theorem printed_conflict {n : ℕ} (hn : Odd n) :
    (anti (2*n)).det = -1 ∧ (anti (2*n)).det ≠ 1 := by
  rw [anti_det,Nat.mul_div_cancel_left _ (by decide),hn.neg_one_pow]
  norm_num

theorem flag_unit (m : ℕ) : top (anti m) = 1 := by
  rw [reverse_factor,anti_det,← mul_pow,neg_one_mul,neg_neg,one_pow]

theorem quaternionic_unit {n : ℕ} {M : Square (2*n)} (hd : M.det = (-1)^n) :
    top M = 1 := by
  rw [reverse_factor,hd,Nat.mul_div_cancel_left _ (by decide),← mul_pow,
    neg_one_mul,neg_neg,one_pow]

theorem even_unchanged {n : ℕ} (hn : Even n) (M : Square (2*n)) : top M = M.det := by
  rw [reverse_factor,Nat.mul_div_cancel_left _ (by decide),hn.neg_one_pow,one_mul]

/-- The first summand in (6.13) has even dimension. -/
theorem split {a b : ℕ} (ha : Even a) (A : Square a) (D : Square b)
    (e : Fin (a+b) ≃ (Fin a ⊕ Fin b)) :
    top ((fromBlocks A 0 0 D).submatrix e e) = top A * top D := by
  have hh : (a+b)/2 = a/2 + b/2 := by obtain ⟨n,rfl⟩ := ha; omega
  rw [reverse_factor,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,hh,pow_add,
    reverse_factor,reverse_factor]
  ring

end BMSZ.Orbit.Orientation
