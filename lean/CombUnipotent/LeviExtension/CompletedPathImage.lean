import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Canonical images under u belong to J on I -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open AdicCompletion

variable {K A D : Type} [Field K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] (I : Ideal A) (J : Ideal D)
    (f : A →ₐ[K] D)

/-- Canonical images under u belong to J on I. -/
theorem completed_path_image (h : I.map f.toRingHom ≤ J)
    (u : AdicCompletion I A →ₐ[K] D) (hu : ∀ a, u (of I A a) = f a) :
    ∀ a ∈ I, u (of I A a) ∈ J := by
  intro a ha
  rw [hu a]
  exact h (Ideal.mem_map_of_mem f.toRingHom ha)

end BMSZ.Theory.LeviExtension.Effective
