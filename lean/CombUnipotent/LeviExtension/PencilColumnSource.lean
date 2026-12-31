import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilColumnLength

/-! # Compute the pencil column width and length on a nonzero input -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

/-- Compute the pencil column width and length on a nonzero input. -/
theorem pencil_column_source (δ : Bool) (n r : ℕ) : pencilColumnWidth δ (n + 1) r = r ∧ pencilColumnLength δ (n + 1) = n := by
  simp [pencilColumnWidth, pencilColumnLength]

end BMSZ.Theory.LeviExtension.Effective
