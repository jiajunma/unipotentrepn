import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Ideal maps along the quotient lift agree with those along f -/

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

/-- Ideal maps along the quotient lift agree with those along f. -/
theorem completed_path_projection (h : I.map f.toRingHom ≤ J) (w : A ⧸ L →ₐ[K] D) (hw : ∀ x : A, w (Ideal.Quotient.mk L x) = f x) : (I.map (Ideal.Quotient.mk L)).map w.toRingHom ≤ J := by
  have hcomp : w.toRingHom.comp (Ideal.Quotient.mk L) = f.toRingHom := by
    apply RingHom.ext
    intro x
    exact hw x
  rw [Ideal.map_map, hcomp]
  exact h

end BMSZ.Theory.LeviExtension.Effective
