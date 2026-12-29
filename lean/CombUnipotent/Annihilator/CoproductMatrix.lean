import CombUnipotent.Annihilator.PrimitiveWord
import CombUnipotent.Annihilator.MatrixAction
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # A diagonal action with coefficients in the enveloping algebra -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {n : ℕ} {M N : Fibre D.U}

namespace Arrays
variable (e : Basis (Fin n) ℂ M.V)

/-- On the finite factor, extend the complex matrix entries by scalars. -/
def finiteMatrix : D.U →ₐ[ℂ] Matrix (Fin n) (Fin n) D.U :=
  ((Algebra.ofId ℂ D.U).mapMatrix).comp
    ((LinearMap.toMatrixAlgEquiv e).toAlgHom.comp M.d)

theorem finite_entry (u : D.U) (i j : Fin n) :
    finiteMatrix e u i j = algebraMap ℂ D.U (e.coord i (M.d u (e j))) := by
  change algebraMap ℂ D.U (LinearMap.toMatrix e e (M.d u) i j) = _
  rw [LinearMap.toMatrix_apply]
  rfl

theorem finite_commute (u v : D.U) :
    Commute (finiteMatrix e u) (Matrix.scalarAlgHom (Fin n) ℂ v) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.scalarAlgHom_apply,Matrix.scalar_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    finite_entry]
  exact Algebra.commutes _ _

def diagonalAction : D.U →ₐ[ℂ] Matrix (Fin n) (Fin n) D.U :=
  (Algebra.TensorProduct.lift (finiteMatrix e) (Matrix.scalarAlgHom (Fin n) ℂ)
    (finite_commute e)).comp D.primitive

theorem diagonal_degree (X : D.L) (i j : Fin n) :
    diagonalAction e (D.gen X) i j =
    (if i = j then D.gen X else 0) + algebraMap ℂ D.U (e.coord i (M.d (D.gen X) (e j))) := by
  rw [diagonalAction,AlgHom.comp_apply,D.primitive_gen,map_add,
    Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul,
    map_one,map_one,mul_one,one_mul,Matrix.add_apply,add_comm,
    finite_entry,Matrix.scalarAlgHom_apply,Matrix.scalar_apply,Matrix.diagonal_apply]

end Arrays
end BMSZ.Counting.Continuation.AV
