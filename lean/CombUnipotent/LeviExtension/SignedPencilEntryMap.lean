import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Each entry reading is compatible with rational-value mapping -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ S R : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → S) (F : E → V) (T : V)
    (D : S ⊗[ℂ] V) (u : S →ₐ[ℂ] R)

/-- Each entry reading is compatible with rational-value mapping. -/
theorem signed_pencil_entry_map
    (hD : ∀ l : Dual ℂ V, rational_value e x (fun y ↦ l (F y - T)) (read l D)) :
    ∀ l : Dual ℂ V,
      rational_value e (fun i ↦ u (x i)) (fun y ↦ l (F y - T))
        (read l (u.toLinearMap.rTensor V D)) := by
  intro l
  have hread : read l (u.toLinearMap.rTensor V D) = u (read l D) :=
    corrected_path_entry u D l (read l D) rfl
  rw [hread]
  exact (hD l).map u

end BMSZ.Theory.LeviExtension.Effective
