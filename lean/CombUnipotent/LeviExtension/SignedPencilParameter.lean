import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # The first coordinate is regular -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)
variable (P : Submodule ℂ V)

/-- The first coordinate is regular. -/
theorem signed_pencil_parameter {E : Type} [AddCommGroup E] [Module ℂ E] {α : Type} [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ)) : BMSZ.Orbit.Eigenflag.regular e (fun y ↦ e y none) := by
  simpa only [MvPolynomial.aeval_X] using
    (rational_value.polynomial e (0 : Option α → ℂ)
      (MvPolynomial.X none)).regular

end BMSZ.Theory.LeviExtension.Effective
