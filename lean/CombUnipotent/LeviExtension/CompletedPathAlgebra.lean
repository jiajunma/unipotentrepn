import CombUnipotent.LeviExtension.CompletedPathLift
import CombUnipotent.LeviExtension.CompletedPathScalar
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Compose the residue lift with the inverse completion equivalence and verify scalar commutation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open AdicCompletion

variable {K A D : Type} [Field K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] (I : Ideal A) (J : Ideal D)
    (f : A →ₐ[K] D)

/-- Compose the residue lift with the inverse completion equivalence and verify scalar commutation. -/
theorem completed_path_algebra [IsAdicComplete J D] (h : I.map f.toRingHom ≤ J) :
    ∃ u : AdicCompletion I A →ₐ[K] D, ∀ a : A, u (of I A a) = f a := by
  obtain ⟨r, hr⟩ := completed_path_lift I J f h
  refine ⟨{ toRingHom := r, commutes' := ?_ }, ?_⟩
  · exact completed_path_scalar I f r hr
  · intro a
    exact hr a

end BMSZ.Theory.LeviExtension.Effective
