import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Evaluation at a right-hand variable returns its parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {ι B : Type} [CommRing B] [Algebra ℂ B]
    (x : σ → Ω) (b : ι → Ω) (F : ι → E → ℂ) (c : ι → B)

/-- Evaluation at a right-hand variable returns its parameter. -/
theorem family_reading_projection (i : ι) : (aeval (Sum.elim x b)) (X (Sum.inr i : σ ⊕ ι) : MvPolynomial (σ ⊕ ι) ℂ) = b i := by
  simp

end BMSZ.Theory.LeviExtension.Effective
