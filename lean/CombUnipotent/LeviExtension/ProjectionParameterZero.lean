import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Constant part of a parameter multiple -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module MvPolynomial
open scoped TensorProduct

/-- Multiplication by either variable has zero constant component. -/
theorem projection_parameter_zero (i : Fin 2) (p : MvPolynomial (Fin 2) ℂ) :
  homogeneousComponent 0 (X i * p) = 0 := by
  rw [homogeneousComponent_zero, coeff_X_mul']; simp

end BMSZ.Theory.LeviExtension.CompactLift
