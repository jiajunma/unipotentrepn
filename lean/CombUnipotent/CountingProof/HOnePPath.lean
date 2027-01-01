import CombUnipotent.CountingProof.HOnePForward
import CombUnipotent.CountingProof.HOnePDetect
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Reverse inclusion of principal spans reads the mixed order. -/
theorem principalSpan_le_iff [Fintype W] (d : Basis W ℂ (W → ℂ)) (i j : W) : principalSpan d j ≤ principalSpan d i ↔ Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) d i j := by
  rw [Wall.mixed (doubleAction W) (c := d) i j]
  exact ⟨principalSpan_reach d i j, principalSpan_of_reach d i j⟩

end BMSZ.Counting.Hecke
