import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Agreement on generators gives agreement of the induced algebra homomorphisms -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {ι B : Type} [CommRing B] [Algebra ℂ B]
    (x : σ → Ω) (b : ι → Ω) (F : ι → E → ℂ) (c : ι → B)

/-- Agreement on generators gives agreement of the induced algebra homomorphisms. -/
theorem family_reading_agreement (z : R →ₐ[ℂ] ℂ) (b' : ι → R) (w : B →ₐ[ℂ] ℂ)
    (h : ∀ i : ι, w (c i) = z (b' i)) :
    ∀ a : MvPolynomial ι ℂ, w (aeval c a) = z (aeval b' a) := by
  have hcomp : w.comp (aeval c) = z.comp (aeval b') := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa using h i
  intro a
  simpa using congrArg (fun f : MvPolynomial ι ℂ →ₐ[ℂ] ℂ => f a) hcomp

end BMSZ.Theory.LeviExtension.Effective
