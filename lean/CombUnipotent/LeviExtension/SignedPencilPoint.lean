import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Algebra homomorphisms transport the coordinate local point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ S R : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → S) (F : E → V) (T : V)
    (D : S ⊗[ℂ] V) (u : S →ₐ[ℂ] R)

/-- Algebra homomorphisms transport the coordinate local point. -/
theorem signed_pencil_point {σ S : Type} [CommRing S] [Algebra ℂ S] (r : MvPowerSeries σ ℂ →ₐ[ℂ] S) : local_point (fun i : σ ↦ r (MvPowerSeries.X i)) := by
  exact (local_point.series σ).map r

end BMSZ.Theory.LeviExtension.Effective
