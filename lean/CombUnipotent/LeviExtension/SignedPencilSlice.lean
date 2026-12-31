import CombUnipotent.LeviExtension.SignedPencilSubmodule
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # Subspace membership is preserved along the pencil -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)
variable (P : Submodule ℂ V)

/-- Subspace membership is preserved along the pencil. -/
theorem signed_pencil_slice (hT : T ∈ P) (hA : A ∈ P) (hHmem : near_zero e (fun y ↦ H y ∈ P)) : near_zero e (fun y ↦ T + (e y none) • A + (e y none) ^ 2 • H y ∈ P) := by
  apply hHmem.mono
  intro y hy
  exact P.add_mem (P.add_mem hT (P.smul_mem (e y none) hA))
    (P.smul_mem ((e y none) ^ 2) hy)

end BMSZ.Theory.LeviExtension.Effective
