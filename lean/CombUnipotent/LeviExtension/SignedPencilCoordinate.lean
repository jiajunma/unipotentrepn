import CombUnipotent.LeviExtension.SignedPencilProjection
import CombUnipotent.LeviExtension.OrbitChartAdd
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # The projected coordinate identity follows by linearity -/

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

/-- The projected coordinate identity follows by linearity. -/
theorem signed_pencil_coordinate (he : ∀ y : U × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1)) (hd : ∀ y : U × ℂ, p (j ⁅d y, N 0⁆) = y.1) : ∀ i : α, w (p (j (⁅d (affine_direction e a), N 0⁆ + (a none).snd • A))) i = (a (some i)).snd + w (p (j A)) i * (a none).snd := by
  have hproj := signed_pencil_projection e d N j p A a hd
  intro i
  rw [hproj]
  exact orbit_chart_add w e a he (p (j A)) i

end BMSZ.Theory.LeviExtension.Effective
