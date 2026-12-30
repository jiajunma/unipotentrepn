import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # The degree of a scaled affine family -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module
open scoped TensorProduct

/-- An affine operator scaled by the first variable raises degree by one when the twist is homogenized. -/
theorem grading_affine_raises {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (H : ℕ → End ℂ (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z))
    (hp : ∀ (i : Fin 2), (∀ w, H 0 ((MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • w) = 0) ∧
      ∀ n w, H (n+1) ((MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • w) =
        (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • H n w)
    (ha : ∀ (A : End ℂ Z) n w, H n (A.lTensor (MvPolynomial (Fin 2) ℂ) w) = A.lTensor (MvPolynomial (Fin 2) ℂ) (H n w))
    (A B : End ℂ Z) :
  (∀ w, H 0 ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • A.lTensor (MvPolynomial (Fin 2) ℂ) w +
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) • B.lTensor (MvPolynomial (Fin 2) ℂ) w) = 0) ∧
      ∀ n w, H (n+1) ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • A.lTensor (MvPolynomial (Fin 2) ℂ) w +
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) • B.lTensor (MvPolynomial (Fin 2) ℂ) w) =
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • A.lTensor (MvPolynomial (Fin 2) ℂ) (H n w) +
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) • B.lTensor (MvPolynomial (Fin 2) ℂ) (H n w) := by
  constructor
  · intro w
    rw [map_add, (hp 0).1, (hp 1).1, add_zero]
  · intro n w
    rw [map_add, (hp 0).2, (hp 1).2, ha A, ha B]

end BMSZ.Theory.LeviExtension.CompactLift
