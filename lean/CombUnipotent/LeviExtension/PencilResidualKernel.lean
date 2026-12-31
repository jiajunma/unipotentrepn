import CombUnipotent.LeviExtension.PencilResidualZero
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # A zero-index row contributes zero after conjugation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (i : Fin l)

/-- A zero-index row contributes zero after conjugation. -/
theorem pencil_residual_kernel (hi : i.val = 0) (u : A.row i) :
    H.X (H.e (Pi.single i u)) = 0 := by
  rw [H.push (Pi.single i u)]
  change H.e (sumMap (fun k : Fin l => shift k.val) (Pi.single i u)) = 0
  rw [OrthogonalFamily.sum_single (X := fun k : Fin l => shift k.val) i u]
  have hshift : shift i.val u = 0 := by
    funext j
    have hjlt : j.val < i.val + 1 := j.isLt
    have hj : j = Fin.last i.val := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    rw [hj]
    simpa using (StringSpace.last (n := i.val) (x := u))
  simp [hshift]

end BMSZ.Theory.LeviExtension.Effective
