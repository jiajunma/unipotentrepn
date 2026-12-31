import CombUnipotent.LeviExtension.CayleyPathSubmodule
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Transfer membership near zero to equality after projection -/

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

/-- Transfer membership near zero to equality after projection. -/
theorem cayley_path_restriction (hj : j.comp U.subtype = LinearMap.id)
    (hF : near_zero e (fun y ↦ F y ∈ U)) :
    near_zero e (fun y ↦ U.subtype (j (F y)) = F y) := by
  refine near_zero.mono hF ?_
  intro y hy
  exact congrArg (fun g : U →ₗ[ℂ] U => U.subtype (g (⟨F y, hy⟩ : U))) hj

end BMSZ.Theory.LeviExtension.Effective
