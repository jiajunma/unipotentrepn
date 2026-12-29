import CombUnipotent.Theory.JAMSAutomorphisms
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fin.Rev

/-! # An isometry in the other orthogonal component in all dimensions at least two -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem orthogonal_gram_rev (n : ℕ) :
    Family.orthogonal.gram n = (@Fin.revPerm n).permMatrix ℂ := by
  ext i j
  have h : j = Fin.rev i ↔ i.val + j.val + 1 = n := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  change (if i.val + j.val + 1 = n then (1 : ℂ) else 0) = _
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  by_cases hj : j = Fin.rev i
  · have hc : i.val + j.val + 1 = n := h.mp hj
    simp_all [Fin.revPerm]
  · have hc : ¬i.val + j.val + 1 = n := by
      intro hc
      exact hj (h.mpr hc)
    simp_all [Fin.revPerm]

theorem perm_gram {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (h : Commute σ τ) :
    (σ.permMatrix ℂ)ᵀ * τ.permMatrix ℂ * σ.permMatrix ℂ = τ.permMatrix ℂ := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul]
  rw [show σ * (τ * σ⁻¹) = τ by
    rw [← mul_assoc, h.eq, mul_assoc, mul_inv_cancel, mul_one]]

theorem swap_det {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    ((Equiv.swap i j).permMatrix ℂ).det = -1 := by
  rw [Matrix.det_permutation, Equiv.Perm.sign_swap h]
  simp

theorem rev_swap (m : ℕ) :
    Commute (@Fin.revPerm (m+1)) (Equiv.swap 0 (Fin.last m)) := by
  unfold Commute SemiconjBy
  rw [Equiv.mul_swap_eq_swap_mul]
  simp only [Fin.revPerm_apply, Fin.rev_zero, Fin.rev_last]
  rw [Equiv.swap_comm (Fin.last m) (0 : Fin (m + 1))]

end BMSZ.Theory.Paper.JAMS.Family
