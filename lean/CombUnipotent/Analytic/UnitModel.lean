import CombUnipotent.Analytic.Comparison
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Group.Units

/-! # The complex Lie algebra and exponential of the group of units -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

variable (R : Type*) [NormedRing R] [NormedAlgebra ℂ R]

/-- Use the associative commutator as Lie bracket only within the unit-group model. -/
@[instance_reducible]
def assocComplexLie : ComplexLie R :=
  letI : LieRing R := LieRing.ofAssociativeRing
  { (inferInstance : NormedAddCommGroup R), (inferInstance : LieRing R),
    (inferInstance : NormedSpace ℂ R), (inferInstance : LieAlgebra ℂ R) with }

/-- The adjoint action in the algebra is ordinary unit conjugation. -/
def unitAdj : Rˣ →* (R ≃ₗ[ℂ] R) where
  toFun u := (MulSemiringAction.toAlgEquiv ℂ R (ConjAct.toConjAct u)).toLinearEquiv
  map_one' := LinearEquiv.ext fun x => one_smul (ConjAct Rˣ) x
  map_mul' u v := LinearEquiv.ext fun x =>
    mul_smul (ConjAct.toConjAct u) (ConjAct.toConjAct v) x

variable {R}

/-- The algebra exponential bundled with its explicit inverse. -/
def unitExp [CompleteSpace R] (x : R) : Rˣ :=
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  letI := NormedSpace.invertibleExp x
  unitOfInvertible (NormedSpace.exp x)

/-- Left multiplication in the regular bimodule. -/
def leftOp (x : R) : R →L[ℂ] R := ContinuousLinearMap.mul ℂ R x

/-- Right multiplication in the regular bimodule. -/
def rightOp (x : R) : R →L[ℂ] R := (ContinuousLinearMap.mul ℂ R).flip x

end BMSZ.Counting.Analytic
