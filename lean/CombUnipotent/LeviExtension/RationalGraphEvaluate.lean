import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Equality of algebra homomorphisms follows from agreement on variables -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)

/-- Equality of algebra homomorphisms follows from agreement on variables. -/
theorem rational_graph_evaluate (p : MvPolynomial σ ℂ) :
    r (aeval k p) = aeval (fun j ↦ r (k j)) p := by
  have h : r.comp (aeval k) = aeval (fun j ↦ r (k j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    change r (aeval k (MvPolynomial.X j)) =
      aeval (fun j ↦ r (k j)) (MvPolynomial.X j)
    rw [aeval_X, aeval_X]
  exact congrArg (fun f : MvPolynomial σ ℂ →ₐ[ℂ] Ω ↦ f p) h

end BMSZ.Theory.LeviExtension.Effective
