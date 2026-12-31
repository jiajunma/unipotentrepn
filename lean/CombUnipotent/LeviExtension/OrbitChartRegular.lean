import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # Compact Lie algebra membership gives the isometric motion estimate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- Compact Lie algebra membership gives the isometric motion estimate. -/
theorem orbit_chart_regular (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (C : ClassicalSpace V) (hd : ∀ y, d y ∈ C.k) : near_zero e (fun y ↦ IsUnit (motion d y) ∧ ∀ v w, C.B (motion d y v) (motion d y w) = C.B v w) := by
  exact motion_isometric (C := C) e (d := d) (fun y ↦ (hd y).1)

end BMSZ.Theory.LeviExtension.Effective
