import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # The origin has zero polynomial coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)

/-- The origin has zero polynomial coefficient. -/
theorem signed_pencil_origin (e : E ≃ₗ[ℂ] (Option α → ℂ)) (T A : V) (H : E → V) : T + (e 0 none) • A + (e 0 none)^2 • H 0 = T := by
  have ht : e (0 : E) none = 0 := by
    simpa using congrFun (map_zero e) none
  rw [ht]
  simp

end BMSZ.Theory.LeviExtension.Effective
