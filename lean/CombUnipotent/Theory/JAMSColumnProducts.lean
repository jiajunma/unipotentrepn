import CombUnipotent.Theory.JAMSQuaternionDecomposition
import CombUnipotent.Theory.MixedParameterQuaternionParts

/-! # Products in the real columns and the two quaternionic blocks -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.MixedParameter
open scoped ComplexConjugate Matrix.Norms.Operator

theorem real_columns_mul {n : ℕ} (x y : Matrix (Fin n) (Fin n) ℝ) :
    realColumns (x * y) = realColumns x * realColumns y := by
  ext i j
  simp [realColumns, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

theorem second_quaternion_matrix_mul {n : ℕ} (x y : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (x * y).map Scalar.second = x.map Scalar.first * y.map Scalar.second + x.map Scalar.second *
      (y.map Scalar.first).map conj := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
  let f : Quaternion ℝ →+ ℂ :=
    { toFun := Scalar.second
      map_zero' := by
        apply Complex.ext <;> simp [Scalar.second]
      map_add' := by
        intro a b
        apply Complex.ext <;> simp [Scalar.second] }
  change f (∑ k, x i k * y k j) = _
  rw [map_sum]
  change (∑ k, Scalar.second (x i k * y k j)) = _
  simp_rw [Scalar.second_mul]
  rw [Finset.sum_add_distrib]

theorem quaternion_blocks_mul {n : ℕ} (a b c d : Mat n) :
    quaternionBlocks a b * quaternionBlocks c d = quaternionBlocks (a * c - b * d.map conj) (a *
      d + b * c.map conj) := by
  have h :
      Matrix.fromBlocks a (-b) (b.map conj) (a.map conj) *
          Matrix.fromBlocks c (-d) (d.map conj) (c.map conj) =
        Matrix.fromBlocks (a * c - b * d.map conj)
          (-(a * d + b * c.map conj))
          ((a * d + b * c.map conj).map conj)
          ((a * c - b * d.map conj).map conj) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;>
      ext i j <;>
      simp [Matrix.mul_apply, Matrix.map_apply, map_sum, map_add, map_mul,
        map_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, sub_eq_add_neg, neg_mul, mul_neg, add_comm]
  let E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ≃ₐ[ℂ] Mat (n + n) :=
    Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := n) (n := n))
  change
    E (Matrix.fromBlocks a (-b) (b.map conj) (a.map conj)) *
        E (Matrix.fromBlocks c (-d) (d.map conj) (c.map conj)) =
      E (Matrix.fromBlocks (a * c - b * d.map conj)
        (-(a * d + b * c.map conj))
        ((a * d + b * c.map conj).map conj)
        ((a * c - b * d.map conj).map conj))
  rw [← map_mul E, h]

theorem first_quaternion_matrix_mul {n : ℕ} (x y : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (x * y).map Scalar.first = x.map Scalar.first * y.map Scalar.first - x.map Scalar.second *
      (y.map Scalar.second).map conj := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply]
  let f : Quaternion ℝ →+ ℂ :=
    { toFun := Scalar.first
      map_zero' := by apply Complex.ext <;> simp [Scalar.first]
      map_add' := by
        intro a b
        apply Complex.ext <;> simp [Scalar.first] }
  change f (∑ k, x i k * y k j) = _
  rw [map_sum]
  change (∑ k, Scalar.first (x i k * y k j)) = _
  simp_rw [Scalar.first_mul]
  rw [Finset.sum_sub_distrib]

end BMSZ.Theory.Paper.JAMS.Family
