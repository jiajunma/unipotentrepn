import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # Membership follows by scalar and additive closure -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)
variable (P : Submodule ℂ V)

/-- Membership follows by scalar and additive closure. -/
theorem signed_pencil_submodule
    {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)
    (P : Submodule ℂ V) (hT : T ∈ P) (hA : A ∈ P) (y : E)
    (hy : H y ∈ P) :
    let N : E → V := fun y => T + (e y none) • A + (e y none)^2 • H y;
    N y ∈ P := by
  change T + (e y none) • A + (e y none)^2 • H y ∈ P
  exact P.add_mem (P.add_mem hT (P.smul_mem _ hA)) (P.smul_mem _ hy)

end BMSZ.Theory.LeviExtension.Effective
