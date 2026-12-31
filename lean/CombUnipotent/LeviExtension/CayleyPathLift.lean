import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # An injective submodule inclusion has a linear left inverse -/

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

/-- An injective submodule inclusion has a linear left inverse. -/
theorem cayley_path_lift : ∃ j : V →ₗ[ℂ] ↥U, j.comp U.subtype = LinearMap.id := by
  obtain ⟨j', hj'⟩ := U.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  exact ⟨j', hj'⟩

end BMSZ.Theory.LeviExtension.Effective
