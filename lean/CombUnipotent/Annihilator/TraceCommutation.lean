import CombUnipotent.Annihilator.TraceEntries

/-! # Commutation with the diagonal action and its effect on traces -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {n : ℕ} {M N : Fibre D.U}
namespace Arrays
open LieAlgebra
variable (K : D.InvariantForm) (e : Basis (Fin n) ℂ M.V)

theorem diagonal_matrix (x : D.L) :
    diagonalAction e (D.gen x) = Matrix.scalar (Fin n) (D.gen x) + finiteMatrix e (D.gen x) := by
  ext i j
  rw [diagonal_degree,Matrix.add_apply,Matrix.scalar_apply,Matrix.diagonal_apply,finite_entry]

theorem universal_commutes (x : D.L) :
    Commute (diagonalAction e (D.gen x)) (universalMatrix K e) := by
  rw [diagonal_matrix]
  apply Matrix.ext
  intro i j
  rw [add_mul,mul_add,Matrix.add_apply,Matrix.add_apply,Matrix.scalar_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  suffices h : D.gen x * universalMatrix K e i j - universalMatrix K e i j * D.gen x =
      (universalMatrix K e * finiteMatrix e (D.gen x)) i j -
      (finiteMatrix e (D.gen x) * universalMatrix K e) i j by
    rw [sub_eq_iff_eq_add.mp h]
    abel
  rw [Matrix.mul_apply,Matrix.mul_apply,universal_commutator,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [finite_entry,finite_entry,← Algebra.commutes,← Algebra.smul_def,← Algebra.smul_def]
  rfl

theorem scalar_trace (x : D.U) (A : Matrix (Fin n) (Fin n) D.U) :
    Matrix.trace (Matrix.scalar (Fin n) x * A) = x * Matrix.trace A ∧
      Matrix.trace (A * Matrix.scalar (Fin n) x) = Matrix.trace A * x := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.scalar_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal,Finset.mul_sum,Finset.sum_mul,and_self]

theorem finite_trace (x : D.U) (A : Matrix (Fin n) (Fin n) D.U) :
    Matrix.trace (finiteMatrix e x * A) = Matrix.trace (A * finiteMatrix e x) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [finite_entry,Algebra.commutes]

theorem trace_generator (x : D.L) (A : Matrix (Fin n) (Fin n) D.U)
    (h : Commute (diagonalAction e (D.gen x)) A) :
    D.gen x * Matrix.trace A = Matrix.trace A * D.gen x := by
  have he := congrArg Matrix.trace h.eq
  rw [diagonal_matrix,add_mul,mul_add,Matrix.trace_add,Matrix.trace_add,
    (scalar_trace _ _).1,(scalar_trace _ _).2,finite_trace] at he
  exact add_right_cancel he

end Arrays
end BMSZ.Counting.Continuation.AV
