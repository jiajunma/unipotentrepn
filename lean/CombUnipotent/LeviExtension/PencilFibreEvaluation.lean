import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Fits at a row identifies its grading signature -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    {D : ILS}

/-- Fits at a row identifies its grading signature. -/
theorem pencil_fibre_evaluation (hf : Fits Q H.X D) (i : Fin l) :
    (A.M i).space.gradingSignature = SYD.value D.unmark i.val := by
  have h := (fits_iff.mp hf) i.val
  rw [h, H.piece i 1, H.piece i (-1)]
  rfl

end BMSZ.Theory.LeviExtension.Effective
