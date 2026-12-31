import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Polynomial evaluation commutes with the algebra homomorphism r′ -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {ι B : Type} [CommRing B] [Algebra ℂ B]
    (x : σ → Ω) (b : ι → Ω) (F : ι → E → ℂ) (c : ι → B)

/-- Polynomial evaluation commutes with the algebra homomorphism r′. -/
theorem family_reading_algebra (b' : ι → R) (r' : R →ₐ[ℂ] Ω) (h : ∀ i : ι, r' (b' i) = b i) : ∀ a : MvPolynomial ι ℂ, r' (aeval b' a) = aeval b a := by
  intro a
  have hhom : r'.comp (aeval b') = (aeval b : MvPolynomial ι ℂ →ₐ[ℂ] Ω) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [h i]
  simpa using congrArg (fun f : MvPolynomial ι ℂ →ₐ[ℂ] Ω => f a) hhom

end BMSZ.Theory.LeviExtension.Effective
