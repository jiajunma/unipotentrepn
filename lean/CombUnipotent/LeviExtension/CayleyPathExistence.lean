import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.CayleyPathCoordinates
import CombUnipotent.LeviExtension.CayleyPathTensor
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Coordinate rational values yield one tensor certificate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ ι : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (b : V ≃ₗ[ℂ] (ι → ℂ)) (F : E → V)
variable (z : ι → MvPowerSeries σ ℂ)

/-- Coordinate rational values yield one tensor certificate. -/
theorem cayley_path_existence (h : regular_vector e F) :
    ∃ D : MvPowerSeries σ ℂ ⊗[ℂ] V, ∀ l : Dual ℂ V,
      rational_value e MvPowerSeries.X (fun y ↦ l (F y)) (read l D) := by
  classical
  let b₀ : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun
  obtain ⟨z₀, hz₀⟩ :=
    cayley_path_coordinates (e := e) (b := b₀) (F := F) h
  refine ⟨∑ i, (z₀ i) ⊗ₜ[ℂ]
      (b₀.symm (Pi.basisFun ℂ (Fin (Module.finrank ℂ V)) i)), ?_⟩
  exact cayley_path_tensor (e := e) (b := b₀) (F := F) (z := z₀) hz₀

end BMSZ.Theory.LeviExtension.Effective
