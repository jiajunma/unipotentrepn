import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Degree shifts on the induced grading -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module
open scoped TensorProduct

/-- Descend both the zero component and the successor component through an intertwining embedding. -/
theorem grading_raises_of_embedding {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    {Y : Type} [AddCommGroup Y] [Module (MvPolynomial (Fin 2) ℂ) Y] [Module ℂ Y]
    (F : ℕ → End ℂ Y) (H : ℕ → End ℂ (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z))
    (j : Y →ₗ[MvPolynomial (Fin 2) ℂ] (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z)) (hj : Function.Injective j)
    (hf : ∀ n y, j (F n y) = H n (j y))
    (D : (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z) → (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z)) (f : Y → Y)
    (hD : (∀ w, H 0 (D w) = 0) ∧ ∀ n w, H (n+1) (D w) = D (H n w))
    (hfj : ∀ y, j (f y) = D (j y)) :
  (∀ y, F 0 (f y) = 0) ∧ ∀ n y, F (n+1) (f y) = f (F n y) := by
  constructor
  · intro y
    apply hj
    rw [hf 0 (f y), hfj y, hD.1 (j y), map_zero j]
  · intro n y
    apply hj
    rw [hf (n + 1) (f y), hfj y, hD.2 n (j y), hfj (F n y), hf n y]

end BMSZ.Theory.LeviExtension.CompactLift
