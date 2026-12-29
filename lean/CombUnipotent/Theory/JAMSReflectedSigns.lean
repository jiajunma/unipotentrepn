import CombUnipotent.Theory.JAMSReflectedEntries
import Mathlib.Tactic.LinearCombination

/-! # Antidiagonal signs and the regular element -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem gram_sign_sq {f : Family} {n : ℕ} (h : classicalSize f n) (i : Fin n) :
    gramSign f i * gramSign f i = 1 := by
  have hi : i.val + i.rev.val + 1 = n := by
    rw [Fin.val_rev]
    omega
  rcases h with rfl | ⟨rfl, _⟩
  · simp only [gramSign, gram, Matrix.of_apply, if_pos hi, one_mul]
  · by_cases hs : i.val < n / 2
    · simp only [gramSign, gram, Matrix.of_apply, if_pos hi, if_pos hs, one_mul]
    · simp only [gramSign, gram, Matrix.of_apply, if_pos hi, if_neg hs, neg_mul_neg, one_mul]

theorem orthogonal_sign {n : ℕ} (i : Fin n) :
    gramSign Family.orthogonal i = 1 := by
  have hanti : i.val + i.rev.val + 1 = n := by
    rw [Fin.val_rev]
    omega
  simp only [gramSign, gram, Matrix.of_apply, if_pos hanti]

theorem symplectic_sign {n : ℕ} (h : Even n) (i : Fin n) :
    gramSign Family.symplectic i.rev = -gramSign Family.symplectic i := by
  obtain ⟨m, hm⟩ := h
  have hanti1 : i.rev.val + i.val + 1 = n := by
    rw [Fin.val_rev]
    omega
  have hanti2 : i.val + i.rev.val + 1 = n := by
    rw [Fin.val_rev]
    omega
  have hop : i.rev.val < n / 2 ↔ ¬ i.val < n / 2 := by
    rw [Fin.val_rev]
    omega
  by_cases hi : i.val < n / 2
  · have hr : ¬ i.rev.val < n / 2 := fun hr => (hop.mp hr) hi
    simp only [gramSign, gram, Matrix.of_apply, Fin.rev_rev, if_pos hanti1,
      if_pos hanti2, if_neg hr, if_pos hi]
  · have hr : i.rev.val < n / 2 := hop.mpr hi
    simp only [gramSign, gram, Matrix.of_apply, Fin.rev_rev, if_pos hanti1,
      if_pos hanti2, if_pos hr, if_neg hi, neg_neg]

theorem separating_rev {n : ℕ} (i : Fin n) :
    separatingEntry i.rev = -separatingEntry i := by
  have h : i.rev.val + i.val + 1 = n := by
    rw [Fin.val_rev]
    omega
  have hc : (i.rev.val : ℂ) + (i.val : ℂ) + 1 = (n : ℂ) := by
    exact_mod_cast h
  unfold separatingEntry
  linear_combination -2 * hc

theorem separating_injective (n : ℕ) :
    Function.Injective (separatingEntry (n := n)) := by
  intro i j h
  unfold separatingEntry at h
  have he : (2 : ℂ) * (i.val : ℂ) = 2 * (j.val : ℂ) := by
    linear_combination -h
  have hv : (i.val : ℂ) = (j.val : ℂ) :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he
  apply Fin.ext
  exact_mod_cast hv

theorem diagonal_matrices_commute {n : ℕ} {A B : Mat n} (hA : A.IsDiag) (hB : B.IsDiag) :
    A * B = B * A := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  exact mul_comm _ _

end BMSZ.Theory.Paper.JAMS.Family
