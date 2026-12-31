import CombUnipotent.LeviExtension.PencilResidualProjection
import CombUnipotent.LeviExtension.PencilResidualWitness
import CombUnipotent.LeviExtension.PencilResidualTangent
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # A nonzero row endomorphism in row zero obstructs the left tangent residual -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (i : Fin l)

/-- A nonzero row endomorphism in row zero obstructs the left tangent residual. -/
theorem pencil_residual_left (hi : i.val = 0) (hy : Y i ≠ 0) :
    ∀ Z : End ℂ V, -(H.e.conj (sumMap Y)) - H.e.conj (sumMap Y) ≠ ⁅Z,H.X⁆ := by
  obtain ⟨x, htx, hlx⟩ :=
    pencil_residual_witness (H := H) (Y := Y) (i := i) hi hy
  refine pencil_residual_tangent (T := H.X) (L := H.e.conj (sumMap Y))
    (x := x) (p := (LinearMap.proj i).comp H.e.symm.toLinearMap) htx ?_ hlx
  exact pencil_residual_projection H Y i hi

end BMSZ.Theory.LeviExtension.Effective
