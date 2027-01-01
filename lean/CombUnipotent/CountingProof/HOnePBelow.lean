import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Every occurring span is a summand. -/
theorem principalSpan_le_rightSpan [Fintype W] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) (i : W) (hi : cellMultiplicity d i X ≠ 0) : principalSpan d i ≤ rightSpan d X := by
  unfold rightSpan
  exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)

end BMSZ.Counting.Hecke
