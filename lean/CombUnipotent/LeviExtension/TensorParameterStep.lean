import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Positive degrees on the polynomial tensor module -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module MvPolynomial
open scoped TensorProduct

/-- On the tensor module multiplying by a parameter shifts the components by one. -/
theorem tensor_parameter_step {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (H : ℕ → End ℂ (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z))
    (hh : ∀ n p z, H n (p ⊗ₜ[ℂ] z) = (homogeneousComponent n p) ⊗ₜ[ℂ] z)
    (i : Fin 2) (n : ℕ)
    (hp : ∀ p : MvPolynomial (Fin 2) ℂ,
      homogeneousComponent (n+1) (X i * p) = X i * homogeneousComponent n p)
    (w : MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z) :
  H (n+1) ((X i : MvPolynomial (Fin 2) ℂ) • w) =
        (X i : MvPolynomial (Fin 2) ℂ) • H n w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul p z =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, hh, hp, hh, TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy =>
    simp only [smul_add, _root_.map_add, hx, hy]

end BMSZ.Theory.LeviExtension.CompactLift
