import CombUnipotent.LeviExtension.CayleyPathRestriction
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Restrict the form and transport its rational value along read_map -/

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

/-- Restrict the form and transport its rational value along read_map. -/
theorem cayley_path_entry (hj : j.comp U.subtype = LinearMap.id) (hF : near_zero e (fun y ↦ F y ∈ U)) (hD : ∀ l : Dual ℂ ↥U, rational_value e MvPowerSeries.X (fun y ↦ l (j (F y))) (read l D)) : ∀ l : Dual ℂ V, rational_value e MvPowerSeries.X (fun y ↦ l (F y)) (read l (U.subtype.lTensor (MvPowerSeries σ ℂ) D)) := by
  intro l
  have hnear := cayley_path_restriction e F U j hj hF
  have hcongr := hnear.mono (fun y hy ↦ congrArg l hy)
  have hval := (hD (l.comp U.subtype)).congr hcongr
  rw [read_map U.subtype l D]
  exact hval

end BMSZ.Theory.LeviExtension.Effective
