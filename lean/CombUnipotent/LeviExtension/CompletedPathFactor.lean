import CombUnipotent.LeviExtension.CompletedPathProjection
import CombUnipotent.LeviExtension.CompletedPathQuotient
import CombUnipotent.LeviExtension.CompletedPathAlgebra
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Factor through the quotient and then lift the quotient completion -/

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

/-- Factor through the quotient and then lift the quotient completion. -/
theorem completed_path_factor [IsAdicComplete J D] (h : I.map f.toRingHom ≤ J) (hL : L ≤ RingHom.ker f.toRingHom) : ∃ u : AdicCompletion (I.map (Ideal.Quotient.mk L)) (A ⧸ L) →ₐ[K] D, ∀ x : A, u (of (I.map (Ideal.Quotient.mk L)) (A ⧸ L) (Ideal.Quotient.mk L x)) = f x := by
  obtain ⟨w, hw⟩ := completed_path_quotient f L hL
  have h₀ : (I.map (Ideal.Quotient.mk L)).map w.toRingHom ≤ J :=
    completed_path_projection I J f L h w hw
  obtain ⟨u, hu⟩ := completed_path_algebra (I.map (Ideal.Quotient.mk L)) J w h₀
  refine ⟨u, ?_⟩
  intro x
  exact (hu (Ideal.Quotient.mk L x)).trans (hw x)

end BMSZ.Theory.LeviExtension.Effective
