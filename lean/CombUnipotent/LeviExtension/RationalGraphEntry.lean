import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Evaluation at the inverse-image point is compatible with z -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)

/-- Evaluation at the inverse-image point is compatible with z. -/
theorem rational_graph_entry (z : R →ₐ[ℂ] ℂ) (p : MvPolynomial σ ℂ) :
    aeval (e (e.symm (fun j ↦ z (k j)))) p = z (aeval k p) := by
  rw [e.apply_symm_apply]
  have h : (aeval (fun j ↦ z (k j)) : MvPolynomial σ ℂ →ₐ[ℂ] ℂ) =
      z.comp (aeval k) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [AlgHom.comp_apply]
  rw [h]
  rfl

end BMSZ.Theory.LeviExtension.Effective
