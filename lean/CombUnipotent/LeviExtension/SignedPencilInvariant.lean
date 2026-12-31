import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # Scalar perturbations of A by H remain in P near zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)
variable (P : Submodule ℂ V)

/-- Scalar perturbations of A by H remain in P near zero. -/
theorem signed_pencil_invariant {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V]
    [Module ℂ V] [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ)) (A : V) (H : E → V)
    (P : Submodule ℂ V) (hA : A ∈ P) (hHmem : near_zero e (fun y ↦ H y ∈ P)) :
    near_zero e (fun y ↦ A + (e y none) • H y ∈ P) := by
  apply hHmem.mono
  intro y hy
  exact P.add_mem hA (P.smul_mem (e y none) hy)

end BMSZ.Theory.LeviExtension.Effective
