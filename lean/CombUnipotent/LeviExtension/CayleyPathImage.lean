import CombUnipotent.LeviExtension.CayleyPathDifference
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion

/-! # Map the subtracted conjugation variation along j -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (a : σ → TrivSqZeroExt ℂ ℂ) (A : End ℂ V)

/-- Map the subtracted conjugation variation along j. -/
theorem cayley_path_image (hx : local_point a) (ha : ∀ i, (a i).fst = 0)
    (hN : variation e a N A) {U : Type} [AddCommGroup U] [Module ℂ U]
    (j : End ℂ V →ₗ[ℂ] U) :
    variation e a (fun y ↦ j (conjugated (motion d y) (N y) - N 0))
      (j (⁅d (affine_direction e a), N 0⁆ + A)) := by
  have hG : variation e a (fun y ↦ conjugated (motion d y) (N y))
      (⁅d (affine_direction e a), N 0⁆ + A) :=
    (motion_variation e d hx ha).conjugated hN (motion_zero d) hx ha
  have hF : variation e a (fun y ↦ conjugated (motion d y) (N y) - N 0)
      (⁅d (affine_direction e a), N 0⁆ + A) := by
    simpa using hG.sub (variation.const e a (N 0))
  simpa using hF.map j

end BMSZ.Theory.LeviExtension.Effective
