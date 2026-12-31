import CombUnipotent.LeviExtension.PencilFibreMatrix
import CombUnipotent.LeviExtension.PencilFibreLimit
import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.Analysis.IntegralMarkOrbitClassification
import CombUnipotent.LeviExtension.PencilResidualRoot

/-! # The pencil widths sum to the first column plus the δ correction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (δ : Bool)

/-- The pencil widths sum to the first column plus the δ correction. -/
theorem pencil_fibre_range (h : δ = true → 0 < l) :
    (∑ i : Fin l, pencilColumnWidth δ i.val (finrank ℂ (A.M i).V)) =
      column H.X 1 + (if δ then 1 else 0) := by
  rw [pencil_fibre_matrix H 1]
  exact pencil_fibre_limit (d := fun i : Fin l => finrank ℂ (A.M i).V) (δ := δ) h

end BMSZ.Theory.LeviExtension.Effective
