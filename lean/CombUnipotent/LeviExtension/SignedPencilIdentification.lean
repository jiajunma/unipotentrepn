import CombUnipotent.LeviExtension.SignedPencilAbsolute
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # The readings of Z and B agree at the mapped local point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ S R : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → S) (F : E → V) (T : V)
    (D : S ⊗[ℂ] V) (u : S →ₐ[ℂ] R)

/-- The readings of Z and B agree at the mapped local point. -/
theorem signed_pencil_identification (hD : ∀ l : Dual ℂ V, rational_value e x (fun y ↦ l (F y - T)) (read l D)) (hx : local_point x) (B : R ⊗[ℂ] V) (hB : ∀ l : Dual ℂ V, rational_value e (fun i ↦ u (x i)) (fun y ↦ l (F y)) (read l B)) : u.toLinearMap.rTensor V D + (1 : R) ⊗ₜ[ℂ] T = B := by
  apply read_ext
  intro l
  have hsum :
      rational_value e (fun i ↦ u (x i))
        ((fun y : E ↦ l (F y - T)) + (fun _ : E ↦ l T))
        (u (read l D) + algebraMap ℂ R (l T)) :=
    ((hD l).map u).add
      (rational_value.constant e (fun i ↦ u (x i)) (l T))
  have hfun :
      (fun y : E ↦ l (F y - T)) + (fun _ : E ↦ l T) =
        (fun y : E ↦ l (F y)) := by
    funext y
    simp [map_sub]
  have hread :
      read l (u.toLinearMap.rTensor V D + (1 : R) ⊗ₜ[ℂ] T) =
        u (read l D) + algebraMap ℂ R (l T) := by
    rw [map_add, corrected_path_entry u D l (read l D) rfl, read_pure]
    simp [Algebra.smul_def]
  have hZ :
      rational_value e (fun i ↦ u (x i)) (fun y ↦ l (F y))
        (read l (u.toLinearMap.rTensor V D + (1 : R) ⊗ₜ[ℂ] T)) := by
    rw [hread]
    rw [hfun] at hsum
    exact hsum
  exact rational_value.unique (hx.map u) hZ (hB l)

end BMSZ.Theory.LeviExtension.Effective
