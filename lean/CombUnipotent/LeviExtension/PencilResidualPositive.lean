import CombUnipotent.LeviExtension.PencilResidualProjection
import CombUnipotent.LeviExtension.PencilResidualWitness
import CombUnipotent.LeviExtension.PencilResidualSeparation
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # A projected witness separates the residual from every bracket -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (i : Fin l)

/-- A projected witness separates the residual from every bracket. -/
theorem pencil_residual_positive (hi : i.val = 0) (hy : Y i ≠ 0) : ∀ Z : End ℂ V, H.e.conj (sumMap Y) - (-(H.e.conj (sumMap Y))) ≠ ⁅Z,H.X⁆ := by
  obtain ⟨x, hx, hl⟩ :=
    pencil_residual_witness (H := H) (Y := Y) (i := i) hi hy
  exact pencil_residual_separation H.X (H.e.conj (sumMap Y))
    ((LinearMap.proj i).comp H.e.symm.toLinearMap : V →ₗ[ℂ] A.row i) x hx
    (pencil_residual_projection H Y i hi) hl

end BMSZ.Theory.LeviExtension.Effective
