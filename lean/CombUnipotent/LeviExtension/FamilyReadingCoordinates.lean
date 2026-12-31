import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Evaluation at an inl variable returns its assigned coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {ι B : Type} [CommRing B] [Algebra ℂ B]
    (x : σ → Ω) (b : ι → Ω) (F : ι → E → ℂ) (c : ι → B)

/-- Evaluation at an inl variable returns its assigned coordinate. -/
theorem family_reading_coordinates (j : σ) : (aeval (Sum.elim x b) : MvPolynomial (σ ⊕ ι) ℂ →ₐ[ℂ] Ω) (X (Sum.inl j : σ ⊕ ι) : MvPolynomial (σ ⊕ ι) ℂ) = x j := by
  simp

end BMSZ.Theory.LeviExtension.Effective
