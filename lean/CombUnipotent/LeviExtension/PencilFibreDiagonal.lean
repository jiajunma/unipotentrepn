import CombUnipotent.LeviExtension.PencilWittEntry

/-! # A natural number above n splits into equality and strict inequality cases -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {l : ℕ} (w d : Fin l → ℕ) (n : ℕ)

/-- A natural number above n splits into equality and strict inequality cases. -/
theorem pencil_fibre_diagonal (i : Fin l) : (if n < w i then d i else 0) = (if w i = n + 1 then d i else 0) + (if n + 1 < w i then d i else 0) := by
  by_cases h₁ : w i = n + 1
  · have h₂ : n < w i := by omega
    have h₃ : ¬ n + 1 < w i := by omega
    rw [if_pos h₂, if_pos h₁, if_neg h₃, add_zero]
  · by_cases h₂ : n + 1 < w i
    · have h₃ : n < w i := by omega
      rw [if_pos h₃, if_neg h₁, if_pos h₂, zero_add]
    · have h₃ : ¬ n < w i := by omega
      rw [if_neg h₃, if_neg h₁, if_neg h₂, add_zero]

end BMSZ.Theory.LeviExtension.Effective
