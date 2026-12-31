import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilColumnLength

/-! # Evaluate both column functions on the zero row -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

/-- Evaluate both column functions on the zero row. -/
theorem pencil_column_target (δ : Bool) (r : ℕ) : pencilColumnWidth δ 0 r = (if δ then 1 else 0) ∧ pencilColumnLength δ 0 = (if δ then 0 else 1) := by
  simp [pencilColumnWidth, pencilColumnLength]

end BMSZ.Theory.LeviExtension.Effective
