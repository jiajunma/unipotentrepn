import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Evaluate the conjugated operator and project back to the same row -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (i : Fin l)

/-- Evaluate the conjugated operator and project back to the same row. -/
theorem pencil_residual_entry (u : A.row i) :
    ((LinearMap.proj i).comp H.e.symm.toLinearMap : V →ₗ[ℂ] A.row i)
      ((H.e.conj (sumMap Y)) (H.e (Pi.single i u))) = Y i u := by
  have h :
      H.e.symm ((H.e.conj (sumMap Y)) (H.e (Pi.single i u))) =
        sumMap Y (Pi.single i u) := by
    change H.e.symm (H.e (sumMap Y (H.e.symm (H.e (Pi.single i u))))) = _
    simp only [LinearEquiv.symm_apply_apply]
  change (H.e.symm ((H.e.conj (sumMap Y)) (H.e (Pi.single i u)))) i = Y i u
  rw [h]
  change Y i ((Pi.single i u) i) = Y i u
  rw [Pi.single_eq_same]

end BMSZ.Theory.LeviExtension.Effective
