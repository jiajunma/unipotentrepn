import CombUnipotent.LeviExtension.CayleyPathDifference
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion

/-! # The displacement variation supplies the required regularity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (a : σ → TrivSqZeroExt ℂ ℂ) (A : End ℂ V)

/-- The displacement variation supplies the required regularity. -/
theorem cayley_path_regular (hx : local_point a) (ha : ∀ i, (a i).fst = 0)
    (hN : variation e a N A) :
    regular_vector e (fun y ↦ conjugated (motion d y) (N y) - N 0) := by
  have hG : variation e a (fun y ↦ conjugated (motion d y) (N y))
      (⁅d (affine_direction e a), N 0⁆ + A) :=
    (motion_variation e d hx ha).conjugated hN (motion_zero d) hx ha
  have hF : variation e a (fun y ↦ conjugated (motion d y) (N y) - N 0)
      (⁅d (affine_direction e a), N 0⁆ + A) := by
    simpa only [sub_zero] using hG.sub (variation.const e a (N 0))
  exact hF.regular

end BMSZ.Theory.LeviExtension.Effective
