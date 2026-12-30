import CombUnipotent.Theory.JAMSMatrixSkewEquivariance
import CombUnipotent.Theory.JAMSQuadratic

/-! # Matrix entries and the ordered product of two linear images -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem matrix_unit_sandwich {n : ℕ} (A B : Mat n) (i j a b : Fin n) :
    (A * Matrix.single i j (1 : ℂ) * B) a b = A a i * B j b := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · have hinner : (A * Matrix.single i j (1 : ℂ)) a j = A a i := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.single]
      · intro k _ hki
        simp [Matrix.single, hki, Ne.symm hki]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    rw [hinner]
  · intro k _ hkj
    have hzero : (A * Matrix.single i j (1 : ℂ)) a k = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      simp [Matrix.single, hkj, Ne.symm hkj]
    rw [hzero, zero_mul]
  · intro h
    exact (h (Finset.mem_univ j)).elim

theorem conjugate_weighted_sum {n : ℕ} (g : (Mat n)ˣ) (w : Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, w i j • (g.val * Matrix.single j i (1 : ℂ) * g.inv)) = g.val * (∑ i, ∑ j, w i j •
      Matrix.single j i (1 : ℂ)) * g.inv := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem linear_product_expansion {n : ℕ} {R : Type} [Ring R] [Algebra ℂ R] (T : Mat n →ₗ[ℂ] R) (A B
    : Mat n) :
    T A * T B = ∑ a, ∑ b, A a b • (T (Matrix.single a b (1 : ℂ)) * T B) := by
  have h := congrArg T (matrix_unit_expansion A)
  simp only [map_sum, map_smul] at h
  rw [← h]
  simp_rw [Finset.sum_mul, smul_mul_assoc]

theorem contraction_sum_swap {n : ℕ} {R : Type} [AddCommMonoid R] (F : Fin n → Fin n → Fin n → Fin
    n → R) :
    (∑ i, ∑ j, ∑ a, ∑ b, F i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b := by
  classical
  calc
    (∑ i, ∑ j, ∑ a, ∑ b, F i j a b) =
        ∑ i, ∑ a, ∑ j, ∑ b, F i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ i, ∑ j, ∑ b, F i j a b := by
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ i, ∑ b, ∑ j, F i j a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]

theorem linear_second_contraction {n : ℕ} {R : Type} [Ring R] [Algebra ℂ R] (T : Mat n →ₗ[ℂ] R) (z
    : R) (w : Fin n → Fin n → ℂ) (A : Fin n → Fin n → Mat n) :
    (∑ i, ∑ j, w i j • (z * T (A i j))) = z * T (∑ i, ∑ j, w i j • A i j) := by simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]

end BMSZ.Theory.Paper.JAMS.Family
