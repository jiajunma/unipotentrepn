import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual

/-! # The pencil column entry is definitional whenever the index exists -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The pencil column entry is definitional whenever the index exists. -/
theorem pencil_column_entry (Q : ClassicalSpace V) (n : ℕ) (x : Fin n → V) (j : Fin n) :
    pencilColumnSign Q n x j = ((-1 : ℂ) ^ j.val) • Q.S (x j) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m => rfl

end BMSZ.Theory.LeviExtension.Effective
