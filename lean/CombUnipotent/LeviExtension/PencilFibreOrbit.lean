import CombUnipotent.LeviExtension.PencilFibreModel
import CombUnipotent.LeviExtension.PencilFibreLeft
import CombUnipotent.LeviExtension.PencilFibreRight
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The fibre model specializes directly to the frame pencil -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (n : ℕ) (a : ℂ)

/-- The fibre model specializes directly to the frame pencil. -/
theorem pencil_fibre_orbit {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A) (n : ℕ) (a : ℂ) : finrank ℂ (Q.kernelEndPiece H.X n a) = (∑ i : Fin l, if i.val+1 = n+1 then finrank ℂ ((A.M i).space.S.eigenspace a) else 0) := by
  let w := fun i : Fin l => i.val + 1
  refine pencil_fibre_model A w Q H.X H.e n a ?_ ?_
  · exact pencil_fibre_left H
  · intro v
    exact H.push v

end BMSZ.Theory.LeviExtension.Effective
