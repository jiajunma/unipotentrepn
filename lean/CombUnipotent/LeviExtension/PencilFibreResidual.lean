import CombUnipotent.LeviExtension.PencilColumnLength
import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilWittEntry

/-! # The residual pencil condition splits at the zero row -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {l : ℕ} (d : Fin l → ℕ) (δ : Bool) (n : ℕ)

/-- The residual pencil condition splits at the zero row. -/
theorem pencil_fibre_residual (i : Fin l) :
    (if pencilColumnLength δ i.val = n + 1 then d i else 0) =
      (if i.val + 1 = (n + 2) + 1 then d i else 0) +
        (if n = 0 ∧ δ = false then (if i.val + 1 = 0 + 1 then d i else 0) else 0) := by
  unfold pencilColumnLength
  cases δ <;> by_cases h : i.val = 0 <;> simp [h] <;> split_ifs <;> omega

end BMSZ.Theory.LeviExtension.Effective
