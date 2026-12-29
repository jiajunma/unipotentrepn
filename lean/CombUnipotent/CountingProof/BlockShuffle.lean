import CombUnipotent.Orbit.Orientation

/-! # The sign of moving the second half of the bad block past an even block
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open BMSZ.Orbit.Orientation Equiv
open scoped Classical

def tailSwap (a b : ℕ) : Equiv.Perm (Fin (a+b)) :=
  Fin.revPerm * finSumFinEquiv.permCongr (Equiv.Perm.sumCongr
    (Fin.revPerm (n := a)) (Fin.revPerm (n := b)))

def splitFirst (m n : ℕ) : (Fin m ⊕ Fin (m + 2*n)) ≃ Fin (2*m+2*n) :=
  finSumFinEquiv.trans (finCongr (by omega))

def blockShuffle (m n : ℕ) : Equiv.Perm (Fin (2*m+2*n)) :=
  (splitFirst m n).permCongr (Equiv.Perm.sumCongr 1 (tailSwap m (2*n)))

theorem revPerm_sign_complex (k : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) : ℂ) = (-1 : ℂ) ^ (k / 2) := by
  have h : (1 : Square k).submatrix id Fin.rev = anti k := by
    ext i j
    simp [anti, Matrix.one_apply, Fin.rev_eq_iff]
  have hh := Matrix.det_permute' (Fin.revPerm (n := k)) (1 : Square k)
  change ((1 : Square k).submatrix id Fin.rev).det = _ at hh
  rw [h, anti_det, Matrix.det_one, mul_one] at hh
  exact hh.symm

theorem blockShuffle_sign (m n : ℕ) : Equiv.Perm.sign (blockShuffle m n) = 1 := by
  unfold blockShuffle tailSwap
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, one_mul,
    map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  apply Units.ext
  apply (Int.cast_injective : Function.Injective (fun z : ℤ ↦ (z : ℂ)))
  simp only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one,
    revPerm_sign_complex]
  rw [show (m + 2 * n) / 2 = m / 2 + n by omega,
    show 2 * n / 2 = n by omega, ← pow_add, ← pow_add,
    show m / 2 + n + (m / 2 + n) = 2 * (m / 2 + n) by omega, pow_mul]
  norm_num


theorem blockShuffle_val (m n : ℕ) (i : Fin (2*m+2*n)) :
    (blockShuffle m n i).val =
      if i.val < m then i.val else if i.val < 2*m then i.val + 2*n else i.val - m := by
  have hs (x : Fin m ⊕ Fin (m + 2*n)) :
      blockShuffle m n (splitFirst m n x) =
        splitFirst m n (Equiv.Perm.sumCongr 1 (tailSwap m (2*n)) x) := by
    unfold blockShuffle
    change splitFirst m n (Equiv.Perm.sumCongr 1 (tailSwap m (2*n))
      ((splitFirst m n).symm (splitFirst m n x))) = _
    rw [Equiv.symm_apply_apply]
  have ht (x : Fin m ⊕ Fin (2*n)) :
      tailSwap m (2*n) (finSumFinEquiv x) =
        Fin.rev (finSumFinEquiv (Equiv.Perm.sumCongr
          (Fin.revPerm (n := m)) (Fin.revPerm (n := 2*n)) x)) := by
    unfold tailSwap
    change Fin.rev (finSumFinEquiv (Equiv.Perm.sumCongr
      (Fin.revPerm (n := m)) (Fin.revPerm (n := 2*n))
      (finSumFinEquiv.symm (finSumFinEquiv x)))) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨x, rfl⟩ := (splitFirst m n).surjective i
  rw [hs]
  cases x with
  | inl j =>
    change j.val = if j.val < m then j.val else
      if j.val < 2*m then j.val + 2*n else j.val - m
    rw [if_pos j.isLt]
  | inr j =>
    change m + (tailSwap m (2*n) j).val =
      if m + j.val < m then m + j.val else
        if m + j.val < 2*m then m + j.val + 2*n else m + j.val - m
    obtain ⟨y, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin (2*n) ≃ Fin (m + 2*n)).surjective j
    rw [ht]
    cases y with
    | inl k =>
      change m + (Fin.rev ((Fin.rev k).castAdd (2*n))).val =
        if m + k.val < m then m + k.val else
          if m + k.val < 2*m then m + k.val + 2*n else m + k.val - m
      simp [Fin.rev] <;> split <;> omega
    | inr k =>
      change m + (Fin.rev (Fin.natAdd m (Fin.rev k))).val =
        if m + (m + k.val) < m then m + (m + k.val) else
          if m + (m + k.val) < 2*m then m + (m + k.val) + 2*n else m + (m + k.val) - m
      simp [Fin.rev] <;> split <;> omega

end BMSZ.Counting.DualGroup
