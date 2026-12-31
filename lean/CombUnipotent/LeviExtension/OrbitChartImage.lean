import CombUnipotent.LeviExtension.OrbitChartRegular
import CombUnipotent.LeviExtension.OrbitChartLinear
import CombUnipotent.LeviExtension.OrbitChartSlice
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # The conjugated slice belongs to C.p near zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- The conjugated slice belongs to C.p near zero. -/
theorem orbit_chart_image (hd : ∀ y, d y ∈ C.k) (hN : near_zero e (fun y ↦ N y ∈ C.p)) :
    near_zero e (fun y ↦ conjugated (motion d y) (N y) ∈ C.p) := by
  have hM : near_zero e (fun y ↦ IsUnit (motion d y) ∧ ∀ v w, C.B (motion d y v) (motion d y w) = C.B v w) :=
    motion_isometric (C := C) e (d := d) (fun y ↦ (hd y).1)
  apply (hM.and hN).mono
  intro y hy
  exact orbit_chart_slice C (motion d y) (N y) (orbit_chart_linear d C hd y) hy.1.1 hy.1.2 hy.2

end BMSZ.Theory.LeviExtension.Effective
