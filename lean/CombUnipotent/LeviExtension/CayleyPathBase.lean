import CombUnipotent.LeviExtension.CayleyPathCentre
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion

/-! # At time zero conjugation disappears and linearity sends the resulting zero to zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (a : σ → TrivSqZeroExt ℂ ℂ) (A : End ℂ V)

/-- At time zero conjugation disappears and linearity sends the resulting zero to zero. -/
theorem cayley_path_base {U : Type} [AddCommGroup U] [Module ℂ U]
    (j : End ℂ V →ₗ[ℂ] U) :
    j (conjugated (motion d 0) (N 0) - N 0) = 0 := by
  have h : conjugated (motion d 0) (N 0) = N 0 := by
    rw [motion_zero d]
    simp [conjugated]
  rw [h, sub_self, map_zero]

end BMSZ.Theory.LeviExtension.Effective
