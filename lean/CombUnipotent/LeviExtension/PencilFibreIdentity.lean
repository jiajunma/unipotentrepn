import CombUnipotent.LeviExtension.PencilFibreDiagonal
import CombUnipotent.LeviExtension.PencilWittEntry

/-! # Summation reduces to an exhaustive natural-number comparison -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {l : ℕ} (w d : Fin l → ℕ) (n : ℕ)

/-- Summation reduces to an exhaustive natural-number comparison. -/
theorem pencil_fibre_identity {l : ℕ} (w d : Fin l → ℕ) (n : ℕ) : (∑ i : Fin l, if n < w i then d i else 0) = (∑ i : Fin l, if w i = n+1 then d i else 0) + (∑ i : Fin l, if n+1 < w i then d i else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  split_ifs <;> omega

end BMSZ.Theory.LeviExtension.Effective
