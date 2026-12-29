import CombUnipotent.Symmetric.MarkedBorelUniversal
import Mathlib.LinearAlgebra.Dual.Defs

/-! # The adjoint action of the diagonal Cartan on matrix entries -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) (d : diagonalLie B) (f : End K V) (i j : Fin n)

def coordinate (i : Fin n) : Dual K (diagonalLie B) :=
  (LinearMap.proj i).comp (diagonalEquiv B).toLinearMap

theorem coordinate_apply : coordinate B i d = entry B d.val i i := rfl

theorem coordinate_basis : d.val (B i) = coordinate B i d • B i :=
  diagonal_apply B d i

def basisAxis (i : Fin n) : diagonalLie B := ⟨proj B i, proj_mem B i⟩

theorem coordinate_axis : coordinate B i (basisAxis B j) = if i = j then 1 else 0 := by
  change entry B (matrixUnit B j j) i i = _
  simp [matrixUnit_entry]

def root (i j : Fin n) : Dual K (diagonalLie B) := coordinate B i - coordinate B j

theorem root_apply : root B i j d = coordinate B i d - coordinate B j d := rfl

def dualRoot (i j : Fin n) : diagonalLie B := basisAxis B i - basisAxis B j

theorem dualRoot_bracket :
    ⁅matrixUnit B i j, matrixUnit B j i⁆ = (dualRoot B i j).val :=
  opposite_bracket B i j

theorem root_pair (h : i ≠ j) : root B i j (dualRoot B i j) = 2 := by
  simp [root_apply, dualRoot, coordinate_axis, h, Ne.symm h, one_add_one_eq_two]

theorem root_neg : -root B i j = root B j i := neg_sub _ _

theorem entry_diagonal (h : i ≠ j) : entry B d.val i j = 0 := by
  simp [entry, coordinate_basis, h]

theorem entry_mul_diagonal : entry B (f * d.val) i j = entry B f i j * coordinate B j d := by
  rw [entry_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), coordinate_apply]
  intro k _ hk
  rw [entry_diagonal B d _ _ hk, mul_zero]

theorem entry_diagonal_mul : entry B (d.val * f) i j = coordinate B i d * entry B f i j := by
  rw [entry_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), coordinate_apply]
  intro k _ hk
  rw [entry_diagonal B d _ _ hk.symm, zero_mul]

theorem entry_action :
    entry B ⁅d.val, f⁆ i j = root B i j d * entry B f i j := by
  rw [entry_lie, entry_diagonal_mul, entry_mul_diagonal, root_apply, sub_mul,
    mul_comm (entry B f i j)]

theorem unit_action : ⁅d.val, matrixUnit B i j⁆ = root B i j d • matrixUnit B i j := by
  apply entry_ext B
  intro k l
  rw [entry_action, entry_smul, matrixUnit_entry]
  split
  · obtain ⟨rfl, rfl⟩ := ‹k = i ∧ l = j›
    rfl
  · rw [mul_zero, mul_zero]

end BMSZ.Counting.Symmetric.Marked.Cartan
