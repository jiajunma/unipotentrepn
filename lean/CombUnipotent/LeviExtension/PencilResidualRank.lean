import CombUnipotent.LeviExtension.PencilResidualRow
import CombUnipotent.LeviExtension.PencilResidualRoot
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The residual row finrank factors as column length times factor dimension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ}
    (A : StringFamily Q l) (δ : Bool)

/-- The residual row finrank factors as column length times factor dimension. -/
theorem pencil_residual_rank (i : Fin l) : finrank ℂ (pencilResidualRow A δ i) = pencilColumnLength δ i.val * finrank ℂ (A.M i).V := by
  change finrank ℂ (Fin (pencilColumnLength δ i.val) → (A.M i).V) = _
  rw [finrank_pi_fintype]
  simp

end BMSZ.Theory.LeviExtension.Effective
