import CombUnipotent.LeviExtension.PencilColumnEntry
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Pointwise evaluation proves the pencil column equality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Pointwise evaluation proves the pencil column equality. -/
theorem pencil_column_right (Q : ClassicalSpace V) (n : ℕ) (w : Fin n → V) : (fun j : Fin n => ((-1:ℂ)^j.val) • Q.S (w j)) = pencilColumnSign Q n w := by
  funext j
  exact (pencil_column_entry Q n w j).symm

end BMSZ.Theory.LeviExtension.Effective
