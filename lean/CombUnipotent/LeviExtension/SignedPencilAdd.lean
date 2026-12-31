import CombUnipotent.LeviExtension.SignedPencilParameter
import CombUnipotent.LeviExtension.SignedPencilConstant
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # Adding a constant preserves coordinate-scaled regularity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)
variable (P : Submodule ℂ V)

/-- Adding a constant preserves coordinate-scaled regularity. -/
theorem signed_pencil_add (hH : regular_vector e H) : regular_vector e (fun y ↦ A + (e y none) • H y) := by
  exact (signed_pencil_constant (e := e) (A := A)).add
    (hH.scale (signed_pencil_parameter e))

end BMSZ.Theory.LeviExtension.Effective
