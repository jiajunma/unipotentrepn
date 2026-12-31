import CombUnipotent.LeviExtension.PencilResidualRank
import CombUnipotent.LeviExtension.PencilResidualRow
import CombUnipotent.LeviExtension.PencilResidualRoot
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Compute the residual dimension by the product and row dimension formulas -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ}
    (A : StringFamily Q l) (δ : Bool)

/-- Compute the residual dimension by the product and row dimension formulas. -/
theorem pencil_residual_center (A : StringFamily Q l) (δ : Bool) :
    finrank ℂ (∀ i, pencilResidualRow A δ i) =
      ∑ i : Fin l, pencilColumnLength δ i.val * finrank ℂ (A.M i).V := by
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => pencil_residual_rank A δ i

end BMSZ.Theory.LeviExtension.Effective
