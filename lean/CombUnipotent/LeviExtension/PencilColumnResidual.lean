import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual

/-! # The column-sign residual identity follows by zero or successor cases -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The column-sign residual identity follows by zero or successor cases. -/
theorem pencil_column_residual (Q : ClassicalSpace V) (n : ℕ) (x : Fin n → V) : pencilColumnSign Q n (pencilStringResidual n x) = -pencilStringResidual n (pencilColumnSign Q n x) := by
  cases n with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ m =>
      exact diag_shift (C:=Q) (n:=m) x

end BMSZ.Theory.LeviExtension.Effective
