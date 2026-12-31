import CombUnipotent.LeviExtension.OrbitChartImage
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # Conjugate membership persists near zero and subtraction removes the origin value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- Conjugate membership persists near zero and subtraction removes the origin value. -/
theorem orbit_chart_difference {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup E] [Module ℂ E] [Finite σ] (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V) (C : ClassicalSpace V) (hd : ∀ y, d y ∈ C.k) (hN : near_zero e (fun y ↦ N y ∈ C.p)) : near_zero e (fun y ↦ conjugated (motion d y) (N y) - N 0 ∈ C.p) := by
  have hconj : near_zero e (fun y ↦ conjugated (motion d y) (N y) ∈ C.p) :=
    orbit_chart_image (e := e) (d := d) (N := N) (C := C) (hd := hd) (hN := hN)
  apply hconj.mono
  intro y hy
  exact C.p.sub_mem hy hN.origin

end BMSZ.Theory.LeviExtension.Effective
