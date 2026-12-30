import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # The quotient algebra lift gives the required factorization -/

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

/-- The quotient algebra lift gives the required factorization. -/
theorem completed_path_quotient (hL : L ≤ RingHom.ker f.toRingHom) :
    ∃ w : A ⧸ L →ₐ[K] D, ∀ x, w (Ideal.Quotient.mk L x) = f x := by
  refine ⟨Ideal.Quotient.liftₐ L f hL, fun x => ?_⟩
  rfl

end BMSZ.Theory.LeviExtension.Effective
