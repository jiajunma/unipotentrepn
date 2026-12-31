import CombUnipotent.LeviExtension.PencilResidualDimension
import CombUnipotent.LeviExtension.PencilResidualRoot
import CombUnipotent.LeviExtension.PencilResidualRow
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The finrank of the residual-root product equals the sum of the column widths -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ}
    (A : StringFamily Q l) (δ : Bool)

/-- The finrank of the residual-root product equals the sum of the column widths. -/
theorem pencil_residual_sum (A : StringFamily Q l) (δ : Bool) :
    finrank ℂ (∀ i : Fin l, pencilResidualRoot A δ i) =
      ∑ i : Fin l, pencilColumnWidth δ i.val (finrank ℂ (A.M i).V) := by
  classical
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact pencil_residual_dimension A δ i

end BMSZ.Theory.LeviExtension.Effective
