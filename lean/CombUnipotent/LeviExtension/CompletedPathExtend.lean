import CombUnipotent.LeviExtension.CompletedPathAlgebra
import CombUnipotent.LeviExtension.CompletedPathUnique
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Construct the completion extension and prove it is unique -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open AdicCompletion

variable {K A D : Type} [Field K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] (I : Ideal A) (J : Ideal D)
    (f : A →ₐ[K] D)

/-- Construct the completion extension and prove it is unique. -/
theorem completed_path_extend [IsAdicComplete J D] (hi : I.FG) (h : I.map f.toRingHom ≤ J) : ∃! u : AdicCompletion I A →ₐ[K] D, ∀ a, u (of I A a) = f a := by
  obtain ⟨u, hu⟩ := completed_path_algebra I J f h
  refine ⟨u, hu, ?_⟩
  intro w hw
  exact completed_path_unique I J f hi h w u hw hu

end BMSZ.Theory.LeviExtension.Effective
