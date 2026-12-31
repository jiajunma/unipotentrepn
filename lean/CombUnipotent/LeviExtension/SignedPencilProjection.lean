import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # Linear projection reduces the goal to hd -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V U Y α : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y] [Finite α]
    (w : U ≃ₗ[ℂ] (α → ℂ)) (e : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (d : U × ℂ →ₗ[ℂ] End ℂ V) (N : U × ℂ → End ℂ V)
    (j : End ℂ V →ₗ[ℂ] Y) (p : Y →ₗ[ℂ] U) (A : End ℂ V)
    (a : Option α → TrivSqZeroExt ℂ ℂ)

/-- Linear projection reduces the goal to hd. -/
theorem signed_pencil_projection
    (e : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (d : U × ℂ →ₗ[ℂ] End ℂ V)
    (N : U × ℂ → End ℂ V)
    (j : End ℂ V →ₗ[ℂ] Y)
    (p : Y →ₗ[ℂ] U)
    (A : End ℂ V)
    (a : Option α → TrivSqZeroExt ℂ ℂ)
    (hd : ∀ y : U × ℂ, p (j ⁅d y,N 0⁆) = y.1) :
    p (j (⁅d (affine_direction e a),N 0⁆ + (a none).snd • A)) =
      (affine_direction e a).1 + (a none).snd • p (j A) := by
  simp only [map_add, map_smul, hd]

end BMSZ.Theory.LeviExtension.Effective
