import CombUnipotent.CountingProof.HOnePAt
import CombUnipotent.CountingProof.HOnePPath
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- An occurrence witness forces inclusion. -/
theorem rightSpan_of_order [Fintype W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (Y : Representation ℂ W U) [Y.IsIrreducible] (h : ConstituentOrder d X Y) : rightSpan d Y ≤ rightSpan d X := by
  obtain ⟨i, j, hi, hj, hij⟩ := h
  rw [rightSpan_at d Y j hj, rightSpan_at d X i hi]
  exact (principalSpan_le_iff d i j).2 hij

end BMSZ.Counting.Hecke
