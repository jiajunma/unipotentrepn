import CombUnipotent.LeviExtension.CayleyPathAction
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion

/-! # Subtracting the constant path leaves the derivative unchanged -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (a : σ → TrivSqZeroExt ℂ ℂ) (A : End ℂ V)

/-- Subtracting the constant path leaves the derivative unchanged. -/
theorem cayley_path_difference
    (hx : local_point a) (ha : ∀ i, (a i).fst = 0) (hN : variation e a N A) :
    variation e a (fun y ↦ conjugated (motion d y) (N y) - N 0)
      (⁅d (affine_direction e a), N 0⁆ + A) := by
  have hM := motion_variation e d hx ha
  have hG := hM.conjugated hN (motion_zero d) hx ha
  have hC := variation.const e a (N 0)
  simpa using hG.sub hC

end BMSZ.Theory.LeviExtension.Effective
