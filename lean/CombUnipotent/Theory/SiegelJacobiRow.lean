import CombUnipotent.Theory.SiegelJacobiBlock

/-! # Relative covariance of symmetric minors under row operations -/

noncomputable section

namespace BMSZ.Theory.SiegelJacobi
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric Matrix

variable {n r : ℕ}

theorem row_block (h : r ≤ n) (i j k l : Fin r) :
    field (row (Fin.castLE h i) (Fin.castLE h j)) (initial h k l) =
      (Matrix.single j i (1 : Entries (Fin n)) * initial h + initial h * (Matrix.single j i (1 : Entries (Fin n)))ᵀ) k l := by
  rw [Matrix.add_apply,Matrix.transpose_single]
  change field _ (entry _ _) = _
  rw [row_entry]
  congr 1
  · by_cases he : k = j
    · subst k
      rw [ite_eq_left rfl,Matrix.single_mul_apply_same,one_mul]
      rfl
    rw [ite_eq_right (fun e ↦ he (Fin.ext (congrArg (@Fin.val n) e))),
      Matrix.single_mul_apply_of_ne _ _ _ _ _ he]
  by_cases he : l = j
  · subst l
    rw [ite_eq_left rfl,Matrix.mul_single_apply_same,mul_one]
    rfl
  rw [ite_eq_right (fun e ↦ he (Fin.ext (congrArg (@Fin.val n) e))),
    Matrix.mul_single_apply_of_ne _ _ _ _ _ he]

theorem row_minor (h : r ≤ n) (i j : Fin r) :
    field (row (Fin.castLE h i) (Fin.castLE h j)) (minor n r) =
      if i = j then (2:ℂ) • minor n r else 0 := by
  rw [minor_eq h,congruence _ _ _ (row_block h i j)]
  by_cases he : i = j
  · simp [he,Matrix.trace]
  simp [Matrix.trace,Matrix.single_apply,he,ite_and]

theorem minors (n : ℕ) : Minors (minor n) := by
  refine ⟨fun _ h ↦ minor_ne h,fun r _ h ↦ ⟨minor_sym h,minor_support h,?_,?_⟩⟩
  · intro i j hi hj he
    exact (row_minor h ⟨i,hi⟩ ⟨j,hj⟩).trans (ite_eq_right (fun e ↦ he (Fin.ext (congrArg (@Fin.val r) e))))
  intro i hi
  exact (row_minor h ⟨i,hi⟩ ⟨i,hi⟩).trans (ite_eq_left rfl)

end BMSZ.Theory.SiegelJacobi
