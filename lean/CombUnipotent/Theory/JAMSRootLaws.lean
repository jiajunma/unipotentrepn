import CombUnipotent.Theory.JAMSPositiveSystem

/-! # Completeness and the normalized coroot identities -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module
open BMSZ.Counting.Continuation.AV

theorem mem_matrixPositive {f : Family} {n : ℕ} (α : (matrixFlag f n).Weight) :
    α ∈ matrixPositive f n ↔ (matrixFlag f n).Positive α := by
  simp only [matrixPositive, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

theorem matrix_coroot_properties {f : Family} {n : ℕ} {α : (matrixFlag f n).Weight} (ha :
    (matrixFlag f n).Positive α) :
    α (matrixCoroot f n α) = 2 ∧ ∃ e z, (matrixFlag f n).HasRoot α e ∧ (matrixFlag f n).HasRoot
      (-α) z ∧ ⁅e,z⁆ = (matrixCoroot f n α).val := by
  classical
  unfold matrixCoroot
  rw [dif_pos ha]
  exact (matrix_root_pair (f := f) (n := n) (α := α) ha).choose_spec

theorem matrix_coroot_zero {f : Family} {n : ℕ} {α : (matrixFlag f n).Weight} (ha : ¬ (matrixFlag f
    n).Positive α) :
    matrixCoroot f n α = 0 := by
  classical
  simp [matrixCoroot, ha]

end BMSZ.Theory.Paper.JAMS.Family
