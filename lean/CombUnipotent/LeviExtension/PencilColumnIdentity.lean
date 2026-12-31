import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual

/-! # Pencil column sign involution -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Pencil column sign involution -/
theorem pencil_column_identity (Q : ClassicalSpace V) (n : ℕ) (x : Fin n → V) :
    pencilColumnSign Q n (pencilColumnSign Q n x) = x := by
  cases n with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ m =>
      change diag Q m (diag Q m x) = x
      exact diag_sq (C := Q) (n := m) x

end BMSZ.Theory.LeviExtension.Effective
