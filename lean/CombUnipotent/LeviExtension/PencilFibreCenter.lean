import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilColumnLength
import CombUnipotent.LeviExtension.PencilWittEntry

/-! # Pull the fixed outer condition out of the sum by case splitting -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {l : ℕ} (d : Fin l → ℕ) (δ : Bool) (n : ℕ)

/-- Pull the fixed outer condition out of the sum by case splitting. -/
theorem pencil_fibre_center {l : ℕ} (d : Fin l → ℕ) (δ : Bool) (n : ℕ) : (∑ i : Fin l, if n = 0 ∧ δ = false then (if i.val+1 = 0+1 then d i else 0) else 0) = if n = 0 ∧ δ = false then (∑ i : Fin l, if i.val+1 = 0+1 then d i else 0) else 0 := by
  by_cases h : n = 0 ∧ δ = false <;> simp [h]

end BMSZ.Theory.LeviExtension.Effective
