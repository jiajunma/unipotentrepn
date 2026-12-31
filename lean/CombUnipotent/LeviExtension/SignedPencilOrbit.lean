import CombUnipotent.LeviExtension.SignedPencilAction
import CombUnipotent.LeviExtension.SignedPencilProjection
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # Project the Cayley variation along p -/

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

/-- Project the Cayley variation along p. -/
theorem signed_pencil_orbit
    (hx : local_point a)
    (ha : ∀ i : Option α, (a i).fst = 0)
    (hN : variation e a N ((a none).snd • A))
    (hd : ∀ y : U × ℂ, p (j ⁅d y, N 0⁆) = y.1) :
    variation e a (fun y ↦ p (j (conjugated (motion d y) (N y) - N 0)))
      ((affine_direction e a).1 + (a none).snd • p (j A)) := by
  have hF := cayley_path_image (e := e) (d := d) (N := N)
    (A := (a none).snd • A) (a := a) hx ha hN j
  have hmap := hF.map p
  have hproj := signed_pencil_projection e d N j p A a hd
  simpa only [hproj] using hmap

end BMSZ.Theory.LeviExtension.Effective
