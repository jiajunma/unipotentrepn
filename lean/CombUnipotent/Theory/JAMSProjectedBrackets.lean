import CombUnipotent.Theory.JAMSReflectedDiagonal

/-! # The diagonal and opposite brackets in the defining Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem orthogonal_antidiagonal {n : ℕ} (hc : classicalSize .orthogonal n) (i : Fin n) :
    projectedUnit hc i i.rev = 0 := by
  apply Subtype.ext
  change (projectedUnit hc i i.rev).val = 0
  rw [projected_unit_pair hc i i.rev, Fin.rev_rev, gram_sign_pair hc i]
  simp [formSymmetry]

theorem projected_diagonal {f : Family} {n : ℕ} (hc : classicalSize f n) (k i j : Fin n) :
    ⁅projectedUnit hc k k, projectedUnit hc i j⁆ = projectedWeight k i j • projectedUnit hc i j
      := by
  have h := reflected_diagonal_identity k i j
  rw [← projected_diagonal_matrix hc k] at h
  have v := congrArg (matrixSkew hc) h
  rw [matrix_skew_commutator, map_smul] at v
  exact v

theorem projected_diagonal_rev {f : Family} {n : ℕ} (hc : classicalSize f n) (i : Fin n) :
    projectedUnit hc i.rev i.rev = -projectedUnit hc i i := by
  apply Subtype.ext
  change (projectedUnit hc i.rev i.rev).val = -(projectedUnit hc i i).val
  rw [projected_diagonal_matrix, projected_diagonal_matrix, Fin.rev_rev, neg_sub]

theorem projected_middle {f : Family} {n : ℕ} (hc : classicalSize f n) {i : Fin n} (hi : i = i.rev)
    :
    projectedUnit hc i i = 0 := by
  apply Subtype.ext
  change (projectedUnit hc i i).val = 0
  rw [projected_diagonal_matrix, ← hi, sub_self]

theorem symplectic_antidiagonal {n : ℕ} (hc : classicalSize .symplectic n) (i : Fin n) :
    (projectedUnit hc i i.rev).val = (2 : ℂ) • Matrix.single i i.rev (1 : ℂ) := by
  rw [projected_unit_pair hc i i.rev, Fin.rev_rev, gram_sign_pair hc i]
  have h : formSymmetry .symplectic = -1 := by
    simp [formSymmetry]
  rw [h, neg_smul, one_smul, sub_neg_eq_add, two_smul]

theorem projected_opposite {f : Family} {n : ℕ} (hc : classicalSize f n) (i j : Fin n) :
    ⁅projectedUnit hc i j, projectedUnit hc j i⁆ = oppositeFactor f i j • (projectedUnit hc i i
      - projectedUnit hc j j) := by
  have h :
      (projectedUnit hc i j).val * Matrix.single j i (1 : ℂ) -
          Matrix.single j i (1 : ℂ) * (projectedUnit hc i j).val =
        oppositeFactor f i j •
          (Matrix.single i i (1 : ℂ) - Matrix.single j j (1 : ℂ)) := by
    by_cases hji : j = i.rev
    · subst j
      rw [projected_antidiagonal hc i, smul_mul_assoc, mul_smul_comm,
        ← smul_sub, matrix_unit_product, matrix_unit_product,
        if_pos rfl, if_pos rfl]
    · simpa only [oppositeFactor, if_neg hji, sub_zero, one_smul] using
        off_reflection_product hc hji
  have v := congrArg (matrixSkew hc) h
  rw [matrix_skew_commutator, map_smul, map_sub] at v
  exact v

end BMSZ.Theory.Paper.JAMS.Family
