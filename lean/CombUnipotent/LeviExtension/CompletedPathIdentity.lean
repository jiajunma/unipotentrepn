import CombUnipotent.LeviExtension.CompletedPathProjection
import CombUnipotent.LeviExtension.CompletedPathQuotient
import CombUnipotent.LeviExtension.CompletedPathRestriction
import CombUnipotent.LeviExtension.CompletedPathUnique
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # The two quotient completion extensions agree -/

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

/-- The two quotient completion extensions agree. -/
theorem completed_path_identity [IsHausdorff J D]
    (hi : (I.map (Ideal.Quotient.mk L)).FG)
    (h : I.map f.toRingHom ≤ J)
    (hL : L ≤ RingHom.ker f.toRingHom)
    (u r : AdicCompletion (I.map (Ideal.Quotient.mk L)) (A ⧸ L) →ₐ[K] D)
    (hu : ∀ x : A,
      u (of (I.map (Ideal.Quotient.mk L)) (A ⧸ L) (Ideal.Quotient.mk L x)) = f x)
    (hr : ∀ x : A,
      r (of (I.map (Ideal.Quotient.mk L)) (A ⧸ L) (Ideal.Quotient.mk L x)) = f x) :
    u = r := by
  obtain ⟨w, hw⟩ := completed_path_quotient f L hL
  have hwJ : (I.map (Ideal.Quotient.mk L)).map w.toRingHom ≤ J :=
    completed_path_projection I J f L h w hw
  have hu' : ∀ y : A ⧸ L,
      u (of (I.map (Ideal.Quotient.mk L)) (A ⧸ L) y) = w y :=
    completed_path_restriction I f L w hw u hu
  have hr' : ∀ y : A ⧸ L,
      r (of (I.map (Ideal.Quotient.mk L)) (A ⧸ L) y) = w y :=
    completed_path_restriction I f L w hw r hr
  exact completed_path_unique (I.map (Ideal.Quotient.mk L)) J w hi hwJ u r hu' hr'

end BMSZ.Theory.LeviExtension.Effective
