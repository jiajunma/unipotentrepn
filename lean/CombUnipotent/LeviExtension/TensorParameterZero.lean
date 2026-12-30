import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Degree zero on the polynomial tensor module -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module MvPolynomial
open scoped TensorProduct

/-- A parameter multiple in the tensor module has zero constant component. -/
theorem tensor_parameter_zero {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (H : ℕ → End ℂ (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z))
    (hh : ∀ n p z, H n (p ⊗ₜ[ℂ] z) = (homogeneousComponent n p) ⊗ₜ[ℂ] z)
    (i : Fin 2) (hp : ∀ p : MvPolynomial (Fin 2) ℂ, homogeneousComponent 0 (X i * p) = 0)
    (w : MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z) :
  H 0 ((X i : MvPolynomial (Fin 2) ℂ) • w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul p z =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, hh, hp, TensorProduct.zero_tmul]
  | add x y hx hy =>
      rw [smul_add, _root_.map_add, hx, hy, add_zero]

end BMSZ.Theory.LeviExtension.CompactLift
