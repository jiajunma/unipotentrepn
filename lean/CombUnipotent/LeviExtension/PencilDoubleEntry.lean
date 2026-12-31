import CombUnipotent.Orbit.Doubling
import CombUnipotent.Orbit.Eigenflag.Gap

/-! # The first entry of moment descent is second plus the tail deficit -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open DualPart (momentDescent)
open scoped Classical

variable {s : Kind} {xs : DualPart} {n : ℕ}

/-- The first entry of moment descent is second plus the tail deficit. -/
theorem pencil_double_entry {xs : DualPart} {n : ℕ} : first (momentDescent xs n) = second xs + (n - xs.tail.sum) := by
  unfold momentDescent
  rw [first_addFirst, first_tail]

end BMSZ.Theory.LeviExtension.Effective
