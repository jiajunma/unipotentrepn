import CombUnipotent.LeviExtension.CayleyPathImage
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # The Cayley path lemma closes the variation goal -/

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

/-- The Cayley path lemma closes the variation goal. -/
theorem signed_pencil_action (hx : local_point a) (ha : ∀ i, (a i).fst = 0) (hN : variation e a N ((a none).snd • A)) : variation e a (fun y ↦ j (conjugated (motion d y) (N y) - N 0)) (j (⁅d (affine_direction e a),N 0⁆ + (a none).snd • A)) := by
  exact cayley_path_image (e := e) (d := d) (N := N) (A := (a none).snd • A) (a := a) hx ha hN j

end BMSZ.Theory.LeviExtension.Effective
