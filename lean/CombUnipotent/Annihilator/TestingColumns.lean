import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Testing columns against a tuple of linear forms
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module Polynomial
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

theorem matrix_of_columns {V : Type} [AddCommGroup V] [Module ℂ V] (f : I → V)
  (L : V →ₗ[ℂ] (I → ℂ)) (v : I → ℂ) :
  (Matrix.of fun i j ↦ L (f j) i).mulVec v = L (∑ j, v j • f j) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

end BMSZ.Counting.Continuation.AV.StringOperator
