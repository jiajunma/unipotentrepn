import CombUnipotent.LeviExtension.PencilResidualZero
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # The residual projection vanishes on the zero row -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (i : Fin l)

/-- The residual projection vanishes on the zero row. -/
theorem pencil_residual_projection (H : Frame A) (Y : ∀ i, End ℂ (A.row i)) (i : Fin l) (hi : i.val = 0) :
    ∀ v : V, ((LinearMap.proj i).comp H.e.symm.toLinearMap : V →ₗ[ℂ] A.row i) (H.X v) = 0 := by
  intro v
  obtain ⟨w, hw⟩ := H.e.surjective v
  have hX : H.X v = H.e (A.X w) := by
    rw [← hw]
    exact H.push w
  change (H.e.symm (H.X v)) i = 0
  rw [hX, H.e.symm_apply_apply]
  change shift i.val (w i) = 0
  funext j
  have hj : j = Fin.last i.val := by
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  rw [hj]
  exact StringSpace.last (w i)

end BMSZ.Theory.LeviExtension.Effective
