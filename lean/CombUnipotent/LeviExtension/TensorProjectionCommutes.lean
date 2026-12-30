import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Acting on the coefficient factor -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module MvPolynomial
open scoped TensorProduct

/-- A coefficient endomorphism commutes with homogeneous projection on the first factor. -/
theorem tensor_projection_commutes {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (H : ℕ → End ℂ (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z))
    (hh : ∀ n p z, H n (p ⊗ₜ[ℂ] z) = (homogeneousComponent n p) ⊗ₜ[ℂ] z)
    (A : End ℂ Z) (n : ℕ) (w : MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z) :
  H n (A.lTensor (MvPolynomial (Fin 2) ℂ) w) =
        A.lTensor (MvPolynomial (Fin 2) ℂ) (H n w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul p z => simp only [LinearMap.lTensor_tmul, hh]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

end BMSZ.Theory.LeviExtension.CompactLift
