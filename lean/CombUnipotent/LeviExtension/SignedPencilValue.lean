import CombUnipotent.LeviExtension.SignedPencilLinear
import CombUnipotent.LeviExtension.SignedPencilCoefficient
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # The pencil variation is computed by its three summands -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V α : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [Finite α] (e : E ≃ₗ[ℂ] (Option α → ℂ))
    (a : Option α → TrivSqZeroExt ℂ ℂ) (T A : V) (H : E → V)

/-- The pencil variation is computed by its three summands. -/
theorem signed_pencil_value
    (hx : local_point a) (ha : ∀ i, (a i).fst = 0) (hH : regular_vector e H) :
    variation e a (fun y ↦ T + (e y none) • A + (e y none) ^ 2 • H y)
      ((a none).snd • A) := by
  have h₁ := variation.add (e := e) (a := a) (variation.const e a T)
    (signed_pencil_linear (e := e) (a := a) (A := A) ha)
  have h₂ := variation.add (e := e) (a := a) h₁
    (signed_pencil_coefficient (e := e) (a := a) (H := H) hx ha hH)
  simpa using h₂

end BMSZ.Theory.LeviExtension.Effective
