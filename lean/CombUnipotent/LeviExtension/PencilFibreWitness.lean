import CombUnipotent.LeviExtension.PencilFibreOrthogonal
import CombUnipotent.LeviExtension.PencilFibreEvaluation
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The spatial invariants and grading signature agree with those prescribed at index zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    {D : ILS}

/-- The spatial invariants and grading signature agree with those prescribed at index zero. -/
theorem pencil_fibre_witness (hf : Fits Q H.X D) (he : Q.ε = 1) (hd : Q.d = 1) (hs : SYD.value D.unmark 0 = (1,1)) (i : Fin l) (hi : i.val = 0) : (A.M i).space.ε = 1 ∧ (A.M i).space.d = 1 ∧ (A.M i).space.gradingSignature = (1,1) := by
  have hεd := pencil_fibre_orthogonal (A := A) he hd i hi
  refine ⟨hεd.1, hεd.2, ?_⟩
  rw [pencil_fibre_evaluation H hf i, hi]
  exact hs

end BMSZ.Theory.LeviExtension.Effective
