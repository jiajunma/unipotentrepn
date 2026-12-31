import CombUnipotent.LeviExtension.FamilyReadingCoordinates
import CombUnipotent.LeviExtension.FamilyReadingProjection
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Reading the variables of r recovers x and b -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {ι B : Type} [CommRing B] [Algebra ℂ B]
    (x : σ → Ω) (b : ι → Ω) (F : ι → E → ℂ) (c : ι → B)

/-- Reading the variables of r recovers x and b. -/
theorem family_reading_family (h : ∀ i, rational_value e x (F i) (b i)) :
    ∀ i, rational_value e
      (fun j ↦ aeval (Sum.elim x b)
        (X (Sum.inl j : σ ⊕ ι) : MvPolynomial (σ ⊕ ι) ℂ))
      (F i)
      (aeval (Sum.elim x b)
        (X (Sum.inr i : σ ⊕ ι) : MvPolynomial (σ ⊕ ι) ℂ)) := by
  intro i
  have hx : (fun j ↦ aeval (Sum.elim x b)
      (X (Sum.inl j : σ ⊕ ι) : MvPolynomial (σ ⊕ ι) ℂ)) = x := by
    funext j
    exact family_reading_coordinates (x := x) (b := b) (j := j)
  have hi : aeval (Sum.elim x b)
      (X (Sum.inr i : σ ⊕ ι) : MvPolynomial (σ ⊕ ι) ℂ) = b i :=
    family_reading_projection (x := x) (b := b) (i := i)
  rw [hx, hi]
  exact h i

end BMSZ.Theory.LeviExtension.Effective
