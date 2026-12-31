import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.CayleyPathConstant
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Origin readings vanish by the constant formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V)
    (D : MvPowerSeries σ ℂ ⊗[ℂ] V)

/-- Origin readings vanish by the constant formula. -/
theorem cayley_path_origin
    (hD : ∀ l : Dual ℂ V, rational_value e MvPowerSeries.X (fun y ↦ l (F y)) (read l D))
    (hF : F 0 = 0) :
    (origin σ ℂ).toLinearMap.rTensor V D = 0 := by
  apply read_ext
  intro l
  rw [corrected_path_entry (origin σ ℂ) D l (read l D) rfl, map_zero]
  simpa only [hF, map_zero] using
    cayley_path_constant (e := e) (F := F) (D := D) hD l

end BMSZ.Theory.LeviExtension.Effective
