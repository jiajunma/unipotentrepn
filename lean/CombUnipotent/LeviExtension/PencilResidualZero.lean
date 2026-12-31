import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # The residual vanishes when the string index is zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (i : Fin l)

/-- The residual vanishes when the string index is zero. -/
theorem pencil_residual_zero (hi : i.val = 0) (u : A.row i) : shift i.val u = 0 := by
  funext j
  have hj : j = Fin.last i.val := by
    apply Fin.ext
    rw [Fin.val_last]
    have hlt := j.isLt
    omega
  rw [hj]
  simpa using (StringSpace.last (n := i.val) u)

end BMSZ.Theory.LeviExtension.Effective
