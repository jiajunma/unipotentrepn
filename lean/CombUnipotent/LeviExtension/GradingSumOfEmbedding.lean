import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Finite sums of the induced projections -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Module
open scoped TensorProduct

/-- Recover each vector using a degree bound in the ambient tensor module. -/
theorem grading_sum_of_embedding {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    {Y : Type} [AddCommGroup Y] [Module (MvPolynomial (Fin 2) ℂ) Y] [Module ℂ Y]
    (F : ℕ → End ℂ Y) (H : ℕ → End ℂ (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z))
    (j : Y →ₗ[MvPolynomial (Fin 2) ℂ] (MvPolynomial (Fin 2) ℂ ⊗[ℂ] Z)) (hj : Function.Injective j)
    (hf : ∀ n y, j (F n y) = H n (j y))
    (h : ∀ w, ∃ m, ∀ N : ℕ, m ≤ N → (∑ i ∈ Finset.range N, H i w) = w)
    (y : Y) :
  ∃ m, ∑ i ∈ Finset.range m, F i y = y := by
  obtain ⟨m, hm⟩ := h (j y)
  refine ⟨m, hj ?_⟩
  rw [map_sum]
  simp_rw [hf]
  exact hm m le_rfl

end BMSZ.Theory.LeviExtension.CompactLift
