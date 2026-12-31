import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Pointwise evaluation reduces the grading anti-commutation to hs -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Z : ∀ i, End ℂ (A.row i))

/-- Pointwise evaluation reduces the grading anti-commutation to hs. -/
theorem pencil_witt_sign (H : Frame A) (Z : ∀ i, End ℂ (A.row i))
    (hs : ∀ (i : Fin l) (x : A.row i),
      diag (A.M i).space i.val (Z i x) = -Z i (diag (A.M i).space i.val x))
    (v : A.module) :
    grading A (sumMap Z v) = -(sumMap Z) (grading A v) := by
  funext i
  change diag (A.M i).space i.val (Z i (v i)) =
    -Z i (diag (A.M i).space i.val (v i))
  exact hs i (v i)

end BMSZ.Theory.LeviExtension.Effective
