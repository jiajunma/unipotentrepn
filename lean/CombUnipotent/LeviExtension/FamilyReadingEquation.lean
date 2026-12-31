import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Specialize the polynomial compatibility to a coordinate variable -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {ι B : Type} [CommRing B] [Algebra ℂ B]
    (x : σ → Ω) (b : ι → Ω) (F : ι → E → ℂ) (c : ι → B)

/-- Specialize the polynomial compatibility to a coordinate variable. -/
theorem family_reading_equation (w : B →ₐ[ℂ] Ω)
    (h : ∀ a : MvPolynomial ι ℂ, w (aeval c a) = aeval b a) :
    ∀ i : ι, w (c i) = b i := by
  intro i
  simpa only [aeval_X] using h (MvPolynomial.X i)

end BMSZ.Theory.LeviExtension.Effective
