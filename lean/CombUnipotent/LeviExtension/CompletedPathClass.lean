import CombUnipotent.LeviExtension.CompletedPathFactor
import CombUnipotent.LeviExtension.CompletedPathIdentity
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Construct and uniquely determine the quotient completion extension -/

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

/-- Construct and uniquely determine the quotient completion extension. -/
theorem completed_path_class [IsAdicComplete J D] (hi : (I.map (Ideal.Quotient.mk L)).FG) (h : I.map f.toRingHom ≤ J) (hL : L ≤ RingHom.ker f.toRingHom) :
    ∃! u : AdicCompletion (I.map (Ideal.Quotient.mk L)) (A ⧸ L) →ₐ[K] D,
      ∀ x, u (of (I.map (Ideal.Quotient.mk L)) (A ⧸ L) (Ideal.Quotient.mk L x)) = f x := by
  obtain ⟨u, hu⟩ := completed_path_factor I J f L h hL
  refine ⟨u, hu, ?_⟩
  intro v hv
  exact completed_path_identity I J f L hi h hL v u hv hu

end BMSZ.Theory.LeviExtension.Effective
