import CombUnipotent.LeviExtension.PencilFibreBasis
import CombUnipotent.LeviExtension.PencilFibreLeft
import CombUnipotent.LeviExtension.PencilFibreRight
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Specialize the fibre basis formula to the frame pencil -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (n : ℕ) (a : ℂ)

/-- Specialize the fibre basis formula to the frame pencil. -/
theorem pencil_fibre_matrix {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A) (n : ℕ) : column H.X n = (∑ i : Fin l, if n < i.val+1 then finrank ℂ (A.M i).V else 0) := by
  let w := fun i : Fin l => i.val + 1
  exact pencil_fibre_basis A w Q H.X H.e n H.mem (pencil_fibre_left H)
    (pencil_fibre_right H n (0 : ℂ))

end BMSZ.Theory.LeviExtension.Effective
