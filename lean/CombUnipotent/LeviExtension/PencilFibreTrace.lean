import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilColumnLength
import CombUnipotent.LeviExtension.PencilWittEntry

/-! # Evaluate the pencil column width by splitting on the zero input and the Boolean flag -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {l : ℕ} (d : Fin l → ℕ) (δ : Bool)

/-- Evaluate the pencil column width by splitting on the zero input and the Boolean flag. -/
theorem pencil_fibre_trace {l : ℕ} (d : Fin l → ℕ) (δ : Bool) (i : Fin l) : pencilColumnWidth δ i.val (d i) = (if 1 < i.val + 1 then d i else 0) + (if i.val = 0 ∧ δ = true then 1 else 0) := by
  by_cases h : i.val = 0
  · cases δ <;> simp [pencilColumnWidth, h]
  · have hlt : 1 < i.val + 1 := by omega
    simp [pencilColumnWidth, h, hlt]

end BMSZ.Theory.LeviExtension.Effective
