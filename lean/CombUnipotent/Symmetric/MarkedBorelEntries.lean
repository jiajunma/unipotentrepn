import CombUnipotent.Symmetric.MarkedMatrixUnit
import Mathlib.Tactic.Abel

/-! # Isolating a matrix unit by bracketing with diagonal projections -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) {i j k : Fin n}

theorem proj_mul (i : Fin n) : proj B i * proj B i = proj B i :=
  matrixUnit_mul B i i i

theorem proj_mul_zero (h : i ≠ j) : proj B i * proj B j = 0 :=
  matrixUnit_mul_zero B i i j j h

theorem unit_bracket (h : i ≠ k) (j : Fin n) :
    ⁅matrixUnit B i j, matrixUnit B j k⁆ = matrixUnit B i k := by
  rw [Ring.lie_def, matrixUnit_mul, matrixUnit_mul_zero B j k i j h.symm, sub_zero]

theorem opposite_bracket (i j : Fin n) :
    ⁅matrixUnit B i j, matrixUnit B j i⁆ = proj B i - proj B j := by
  rw [Ring.lie_def, matrixUnit_mul, matrixUnit_mul, matrixUnit_diag, matrixUnit_diag]

theorem diagonal_bracket (h : i ≠ j) :
    ⁅proj B i - proj B j, matrixUnit B i j⁆ = (2 : K) • matrixUnit B i j := by
  rw [sub_lie, show proj B i = matrixUnit B i i from rfl,
    show proj B j = matrixUnit B j j from rfl, unit_bracket B h, ← lie_skew,
    unit_bracket B h, sub_neg_eq_add, two_smul]

theorem double_bracket (h : i ≠ j) (a : End K V) :
    ⁅⁅proj B i, a⁆, proj B j⁆ = proj B i * a * proj B j + proj B j * a * proj B i := by
  rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, mul_assoc a,
    proj_mul_zero B h, mul_zero, ← mul_assoc (proj B j) (proj B i),
    proj_mul_zero B h.symm, zero_mul, sub_zero, zero_sub, sub_neg_eq_add, mul_assoc (proj B j)]

theorem isolate (h : i ≠ j) (a : End K V) :
    let z := ⁅⁅proj B i, a⁆, proj B j⁆
    z + ⁅proj B i, z⁆ = (2 * entry B a i j) • matrixUnit B i j := by
  dsimp only
  have h₁ : ⁅proj B i, proj B i * a * proj B j⁆ = proj B i * a * proj B j := by
    rw [Ring.lie_def, ← mul_assoc, ← mul_assoc, proj_mul, mul_assoc _ (proj B j),
      proj_mul_zero B h.symm, mul_zero, sub_zero]
  have h₂ : ⁅proj B i, proj B j * a * proj B i⁆ = -(proj B j * a * proj B i) := by
    rw [Ring.lie_def, ← mul_assoc, ← mul_assoc, proj_mul_zero B h, zero_mul, zero_mul,
      mul_assoc _ (proj B i), proj_mul, zero_sub]
  rw [double_bracket B h, lie_add, h₁, h₂, mul_smul, ← extract_entry, two_smul]
  abel

variable [CharZero K] {H : LieSubalgebra K (End K V)}

theorem extract_unit (hd : diagonalLie B ≤ H) {a : End K V} (ha : a ∈ H)
    (he : entry B a i j ≠ 0) : matrixUnit B i j ∈ H := by
  by_cases h : i = j
  · subst j
    exact hd (proj_mem B i)
  have hp := hd (proj_mem B i)
  have hz := H.lie_mem (H.lie_mem hp ha) (hd (proj_mem B j))
  have hm := H.add_mem hz (H.lie_mem hp hz)
  rw [isolate B h] at hm
  have hn : 2 * entry B a i j ≠ 0 := mul_ne_zero two_ne_zero he
  simpa only [inv_smul_smul₀ hn] using H.smul_mem (2 * entry B a i j)⁻¹ hm

end BMSZ.Counting.Symmetric.Marked.Cartan
