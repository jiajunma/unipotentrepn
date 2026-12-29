import CombUnipotent.Analytic.MatrixGrading
import CombUnipotent.Orbit.NeutralTriple
import CombUnipotent.Orbit.Rank
import Mathlib.Algebra.Lie.Matrix

/-! # A principal raising matrix and its lowering partner -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Orbit.StringSpace

/-- The single upper shift, with a separate empty block. -/
def matrixRaising : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ
  | 0 => 0
  | n + 1 => LinearMap.toMatrix' (shift (V := ℂ) n)

/-- The lowering partner has the usual quadratic coefficients on the subdiagonal. -/
def matrixLowering : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ
  | 0 => 0
  | n + 1 => LinearMap.toMatrix' (lowering (V := ℂ) n)

/-- The power ranks used to compare matrix conjugacy classes. -/
def matrixPowerRank {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (k : ℕ) :=
  BMSZ.Orbit.powerRank (Matrix.toLin' X) k

end BMSZ.Counting.Analytic
