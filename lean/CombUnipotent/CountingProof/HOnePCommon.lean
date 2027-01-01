import CombUnipotent.CountingProof.HOnePWitness
import CombUnipotent.CountingProof.HOnePRecover
import CombUnipotent.CountingProof.HOnePAt
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Equality of right spans is equivalent to a common occurrence. -/
theorem right_common_iff [Fintype W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (Y : Representation ℂ W U) [Y.IsIrreducible] : rightSpan d X = rightSpan d Y ↔ ∃ i : W, cellMultiplicity d i X ≠ 0 ∧ cellMultiplicity d i Y ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i, hiX, hi⟩ := rightSpan_witness d X
    refine ⟨i, hiX, ?_⟩
    apply (rightSpan_eq_iff d Y i).mp
    exact h.symm.trans hi
  · rintro ⟨i, hiX, hiY⟩
    exact (rightSpan_at d X i hiX).trans (rightSpan_at d Y i hiY).symm

end BMSZ.Counting.Hecke
