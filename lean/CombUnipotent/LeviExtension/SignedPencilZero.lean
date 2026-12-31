import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # A zero first component forces the square to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)

/-- A zero first component forces the square to vanish. -/
theorem signed_pencil_zero {α : Type} (a : Option α → TrivSqZeroExt ℂ ℂ) (h : (a none).fst = 0) : a none * a none = 0 := by
  apply TrivSqZeroExt.ext
  · simp [h]
  · simp [h, smul_eq_mul]

end BMSZ.Theory.LeviExtension.Effective
