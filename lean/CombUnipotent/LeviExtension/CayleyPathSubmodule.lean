import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # On elements of U, j is compatible with the subtype inclusion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V)
    (U : Submodule ℂ V) (j : V →ₗ[ℂ] ↥U)
    (D : MvPowerSeries σ ℂ ⊗[ℂ] ↥U)
    {R : Type} [CommRing R] [Algebra ℂ R] (u : MvPowerSeries σ ℂ →ₐ[ℂ] R)

/-- On elements of U, j is compatible with the subtype inclusion. -/
theorem cayley_path_submodule (hj : j.comp U.subtype = LinearMap.id) (v : V) (hv : v ∈ U) : U.subtype (j v) = v := by
  have h : j v = (⟨v, hv⟩ : ↥U) := by
    simpa using LinearMap.congr_fun hj (⟨v, hv⟩ : ↥U)
  simpa using congrArg (fun w : ↥U => (w : V)) h

end BMSZ.Theory.LeviExtension.Effective
