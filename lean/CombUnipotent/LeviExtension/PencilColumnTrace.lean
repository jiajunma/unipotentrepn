import CombUnipotent.LeviExtension.PencilColumnSource
import CombUnipotent.LeviExtension.PencilColumnTarget
import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilColumnLength

/-! # Separate the zero row and the split flag, then reduce to natural-number arithmetic -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

/-- Separate the zero row and the split flag, then reduce to natural-number arithmetic. -/
theorem pencil_column_trace (δ : Bool) (m r : ℕ) (h : m = 0 → δ = true → r = 2) : 2 * pencilColumnWidth δ m r + pencilColumnLength δ m * r = (m + 1) * r := by
  cases m with
  | zero =>
      cases δ with
      | false =>
          simp [pencilColumnWidth, pencilColumnLength]
      | true =>
          have hr : r = 2 := h rfl rfl
          subst r
          simp [pencilColumnWidth, pencilColumnLength]
  | succ k =>
      simp [pencilColumnWidth, pencilColumnLength] <;> ring

end BMSZ.Theory.LeviExtension.Effective
