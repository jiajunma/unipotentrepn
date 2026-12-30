import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Positive components of a parameter multiple -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module MvPolynomial
open scoped TensorProduct

/-- Move one variable through projection using the degree of the remaining monomial. -/
theorem projection_parameter_step (i : Fin 2) (p : MvPolynomial (Fin 2) ℂ) (n : ℕ)
    (hd : ∀ d : Fin 2 →₀ ℕ, i ∈ d.support → (d - Finsupp.single i 1).degree + 1 = d.degree) :
  homogeneousComponent (n+1) (X i * p) = X i * homogeneousComponent n p := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_homogeneousComponent, coeff_X_mul', coeff_X_mul', coeff_homogeneousComponent]
  by_cases hi : i ∈ d.support
  · have he : d.degree = n + 1 ↔ (d - Finsupp.single i 1).degree = n := by
      rw [← hd d hi, Nat.succ.injEq]
    simp [hi, he]
  · simp [hi]

end BMSZ.Theory.LeviExtension.CompactLift
