import CombUnipotent.LeviExtension.PencilResidualKernel
import CombUnipotent.LeviExtension.PencilResidualEntry
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # A boundary-supported vector gives the required nonzero residual projection -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (i : Fin l)

/-- A boundary-supported vector gives the required nonzero residual projection. -/
theorem pencil_residual_witness (hi : i.val = 0) (hy : Y i ≠ 0) :
    ∃ x : V, H.X x = 0 ∧ ((LinearMap.proj i).comp H.e.symm.toLinearMap : V →ₗ[ℂ] A.row i) ((H.e.conj (sumMap Y)) x) ≠ 0 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : A.row i, Y i u ≠ 0 := by
    by_contra h
    have hzero : ∀ u : A.row i, Y i u = 0 := by
      intro u
      by_contra hu
      exact h ⟨u, hu⟩
    apply hy
    apply LinearMap.ext
    intro u
    simpa using hzero u
  refine ⟨H.e (Pi.single i u),
    pencil_residual_kernel (H := H) (i := i) hi u, ?_⟩
  rw [pencil_residual_entry (H := H) (Y := Y) (i := i) u]
  exact hu

end BMSZ.Theory.LeviExtension.Effective
