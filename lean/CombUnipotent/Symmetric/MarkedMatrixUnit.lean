import CombUnipotent.Symmetric.MarkedDiagonalLie
import Mathlib.Algebra.Lie.Solvable
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Matrix entries and root vectors for a diagonal Cartan subalgebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) (a b : End K V) (i j k l : Fin n)

def entry (a : End K V) (i j : Fin n) : K := B.repr (a (B j)) i

theorem entry_matrix : entry B a i j = LinearMap.toMatrix B B a i j :=
  (LinearMap.toMatrix_apply B B a i j).symm

theorem entry_ext (h : ∀ i j, entry B a i j = entry B b i j) : a = b :=
  B.ext fun j ↦ B.repr.injective (Finsupp.ext fun i ↦ h i j)

theorem entry_zero : entry B 0 i j = 0 := by simp [entry]

theorem entry_add : entry B (a + b) i j = entry B a i j + entry B b i j := by
  simp [entry]

theorem entry_sub : entry B (a - b) i j = entry B a i j - entry B b i j := by
  simp [entry]

theorem entry_smul (c : K) : entry B (c • a) i j = c * entry B a i j := by
  simp [entry]

theorem entry_mul : entry B (a * b) i j = ∑ k, entry B a i k * entry B b k j := by
  simp only [entry_matrix, LinearMap.toMatrix_mul, Matrix.mul_apply]

theorem entry_lie :
    entry B ⁅a, b⁆ i j = entry B (a * b) i j - entry B (b * a) i j := by
  rw [Ring.lie_def, entry_sub]

def matrixUnit (i j : Fin n) : End K V := (B.coord j).smulRight (B i)

theorem matrixUnit_apply (v : V) : matrixUnit B i j v = B.repr v j • B i := rfl

theorem matrixUnit_self : matrixUnit B i j (B j) = B i := by simp [matrixUnit_apply]

theorem matrixUnit_ne_zero : matrixUnit B i j ≠ 0 := by
  intro e
  have h := matrixUnit_self B i j
  rw [e, LinearMap.zero_apply] at h
  exact B.ne_zero i h.symm

theorem matrixUnit_entry :
    entry B (matrixUnit B i j) k l = if k = i ∧ l = j then 1 else 0 := by
  by_cases h : k = i
  · subst k
    by_cases e : l = j
    · subst l
      simp [entry, matrixUnit_self]
    · simp [entry, matrixUnit_apply, e, Ne.symm e]
  · simp [entry, matrixUnit_apply, h]

theorem matrixUnit_diag : matrixUnit B i i = proj B i := rfl

theorem matrixUnit_mul : matrixUnit B i j * matrixUnit B j k = matrixUnit B i k := by
  ext v
  rw [mul_apply_eq_comp, matrixUnit_apply B j, map_smul, matrixUnit_self, matrixUnit_apply]

theorem matrixUnit_mul_zero (h : j ≠ k) : matrixUnit B i j * matrixUnit B k l = 0 := by
  ext v
  rw [mul_apply_eq_comp, matrixUnit_apply B k, map_smul, matrixUnit_apply]
  simp [h]

theorem extract_entry :
    proj B i * a * proj B j = entry B a i j • matrixUnit B i j := by
  ext v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, proj_apply B j, map_smul, map_smul,
    proj_apply, LinearMap.smul_apply, matrixUnit_apply]
  exact smul_comm _ _ _

end BMSZ.Counting.Symmetric.Marked.Cartan
