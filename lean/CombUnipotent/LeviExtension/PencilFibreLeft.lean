import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The fibre identity follows directly from H.grade -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (n : ℕ) (a : ℂ)

/-- The fibre identity follows directly from H.grade. -/
theorem pencil_fibre_left : ∀ v : A.module, Q.S (H.e v) = H.e (fun i => pencilColumnSign (A.M i).space (i.val+1) (v i)) := by
  intro v
  exact H.grade v

end BMSZ.Theory.LeviExtension.Effective
