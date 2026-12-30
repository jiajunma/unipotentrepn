import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Surjectivity of the quotient map gives the required pointwise equality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open AdicCompletion

variable {K A D : Type} [Field K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] (I : Ideal A) (J : Ideal D)
    (f : A →ₐ[K] D)
    (L : Ideal A)

/-- Surjectivity of the quotient map gives the required pointwise equality. -/
theorem completed_path_restriction (w : A ⧸ L →ₐ[K] D)
    (hw : ∀ (x : A), w (Ideal.Quotient.mk L x) = f x)
    (u : AdicCompletion (I.map (Ideal.Quotient.mk L)) (A ⧸ L) →ₐ[K] D)
    (hu : ∀ (x : A), u (of (I.map (Ideal.Quotient.mk L)) (A ⧸ L) (Ideal.Quotient.mk L x)) = f x) :
    ∀ (y : A ⧸ L), u (of (I.map (Ideal.Quotient.mk L)) (A ⧸ L) y) = w y := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (hu x).trans (hw x).symm

end BMSZ.Theory.LeviExtension.Effective
