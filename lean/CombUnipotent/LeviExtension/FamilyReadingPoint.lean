import CombUnipotent.LeviExtension.FamilyReadingCoordinates
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # The reading tuple is the original point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {ι B : Type} [CommRing B] [Algebra ℂ B]
    (x : σ → Ω) (b : ι → Ω) (F : ι → E → ℂ) (c : ι → B)

/-- The reading tuple is the original point. -/
theorem family_reading_point (hx : local_point x) :
    local_point (fun j ↦ aeval (Sum.elim x b)
      (X (Sum.inl j : σ ⊕ ι) : MvPolynomial (σ ⊕ ι) ℂ)) := by
  have h : (fun j ↦ aeval (Sum.elim x b)
      (X (Sum.inl j : σ ⊕ ι) : MvPolynomial (σ ⊕ ι) ℂ)) = x := by
    funext j
    exact family_reading_coordinates (x := x) (b := b) j
  rw [h]
  exact hx

end BMSZ.Theory.LeviExtension.Effective
