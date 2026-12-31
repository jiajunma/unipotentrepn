import CombUnipotent.LeviExtension.OrbitChartDifference
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # The slice belongs to C.g near zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- The slice belongs to C.g near zero. -/
theorem orbit_chart_entry (hd : ∀ y, d y ∈ C.k)
    (hN : near_zero e (fun y ↦ N y ∈ C.p)) :
    near_zero e (fun y ↦ (conjugated (motion d y) (N y) - N 0) ∈ C.g) := by
  exact (orbit_chart_difference e d N C hd hN).mono (fun y hy ↦ hy.1)

end BMSZ.Theory.LeviExtension.Effective
