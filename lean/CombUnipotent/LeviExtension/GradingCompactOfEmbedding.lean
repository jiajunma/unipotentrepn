import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Compact translations on the induced grading -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module
open scoped TensorProduct

/-- Test commutation with projection after embedding in the space of polynomial sections. -/
theorem grading_compact_of_embedding {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    {Y : Type} [AddCommGroup Y] [Module (MvPolynomial (Fin 2) ℂ) Y] [Module ℂ Y]
    (F : ℕ → End ℂ Y) (H : ℕ → End ℂ (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z))
    (j : Y →ₗ[MvPolynomial (Fin 2) ℂ] (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z)) (hj : Function.Injective j)
    (hf : ∀ n y, j (F n y) = H n (j y))
    (A : End ℂ Z) (f : Y → Y)
    (ha : ∀ n w, H n (A.lTensor (MvPolynomial (Fin 2) ℂ) w) = A.lTensor (MvPolynomial (Fin 2) ℂ) (H n w))
    (hfj : ∀ y, j (f y) = A.lTensor (MvPolynomial (Fin 2) ℂ) (j y)) (n : ℕ) (y : Y) :
  F n (f y) = f (F n y) := by
  apply hj
  rw [hf, hfj, hfj, hf, ha]

end BMSZ.Theory.LeviExtension.CompactLift
