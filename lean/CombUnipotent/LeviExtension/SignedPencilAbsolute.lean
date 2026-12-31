import CombUnipotent.LeviExtension.SignedPencilEntryMap
import CombUnipotent.LeviExtension.SignedPencilRead
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Map the centred value and then uncentre it -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ S R : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → S) (F : E → V) (T : V)
    (D : S ⊗[ℂ] V) (u : S →ₐ[ℂ] R)

/-- Map the centred value and then uncentre it. -/
theorem signed_pencil_absolute (hD : ∀ l : Dual ℂ V, rational_value e x (fun y ↦ l (F y - T)) (read l D)) :
    ∀ l : Dual ℂ V, rational_value e (fun i ↦ u (x i)) (fun y ↦ l (F y))
      (read l (u.toLinearMap.rTensor V D + (1 : R) ⊗ₜ[ℂ] T)) := by
  intro l
  have hcentral : rational_value e (fun i ↦ u (x i))
      (fun y ↦ l (F y - T)) (u (read l D)) := (hD l).map u
  have hconst : rational_value e (fun i ↦ u (x i))
      (fun _ ↦ l T) (algebraMap ℂ R (l T)) :=
    rational_value.constant e (fun i ↦ u (x i)) (l T)
  have hsum : rational_value e (fun i ↦ u (x i))
      (fun y ↦ l (F y - T) + l T)
      (u (read l D) + algebraMap ℂ R (l T)) := hcentral.add hconst
  have hpoint : ∀ y : E, l (F y - T) + l T = l (F y) := by
    intro y
    simp only [map_sub, sub_add_cancel]
  have hresult : rational_value e (fun i ↦ u (x i))
      (fun y ↦ l (F y)) (u (read l D) + algebraMap ℂ R (l T)) :=
    hsum.congr (near_zero.all hpoint)
  have hread : read l (u.toLinearMap.rTensor V D + (1 : R) ⊗ₜ[ℂ] T) =
      u (read l D) + algebraMap ℂ R (l T) := by
    rw [map_add, corrected_path_entry u D l (read l D) rfl,
      signed_pencil_read T l]
  rw [hread]
  exact hresult

end BMSZ.Theory.LeviExtension.Effective
