import CombUnipotent.LeviExtension.LaurentSectionExtension

/-! # Tensor and Finsupp induction reduce equality to the pure single-degree generators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Tensor and Finsupp induction reduce equality to the pure single-degree generators. -/
theorem laurent_geometric_induction {Z : Type} [AddCommGroup Z] [Module Ω Z]
    (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (R : (Ω ⊗[ℂ] M) →ₗ[Ω] Z)
    (S : (Ω ⊗[ℂ] M) →ₗ[Ω] Z)
    (h : ∀ (z : Ω) (i : ℤ) (x : F),
      R (z ⊗ₜ[ℂ] e.symm (Finsupp.single i x)) =
        S (z ⊗ₜ[ℂ] e.symm (Finsupp.single i x))) :
    ∀ v : Ω ⊗[ℂ] M, R v = S v := by
  intro v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw =>
      simp only [map_add, hu, hw]
  | tmul z m =>
      have H : ∀ p : ℤ →₀ F,
          R (z ⊗ₜ[ℂ] e.symm p) = S (z ⊗ₜ[ℂ] e.symm p) := by
        intro p
        induction p using Finsupp.induction_linear with
        | zero => simp
        | add p q hp hq =>
            simp only [map_add, TensorProduct.tmul_add, hp, hq]
        | single i x => exact h z i x
      simpa using H (e m)

end BMSZ.Theory.LeviExtension.Effective
