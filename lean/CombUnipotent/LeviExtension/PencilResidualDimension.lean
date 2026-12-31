import CombUnipotent.LeviExtension.PencilResidualRoot
import CombUnipotent.LeviExtension.PencilResidualRow
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The residual function space has the stated width -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ}
    (A : StringFamily Q l) (δ : Bool)

/-- The residual function space has the stated width. -/
theorem pencil_residual_dimension (i : Fin l) : finrank ℂ (pencilResidualRoot A δ i) = pencilColumnWidth δ i.val (finrank ℂ (A.M i).V) := by
  simp [pencilResidualRoot]

end BMSZ.Theory.LeviExtension.Effective
