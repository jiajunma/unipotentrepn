import CombUnipotent.CountingProof.HOnePWitness
import CombUnipotent.CountingProof.HOnePPath
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Span inclusion supplies both occurrence witnesses. -/
theorem right_order_of_span [Fintype W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible]
    (Y : Representation ℂ W U) [Y.IsIrreducible]
    (h : rightSpan d Y ≤ rightSpan d X) :
    ConstituentOrder d X Y := by
  obtain ⟨i, hi, hXi⟩ := rightSpan_witness d X
  obtain ⟨j, hj, hYj⟩ := rightSpan_witness d Y
  refine ⟨i, j, hi, hj, (principalSpan_le_iff d i j).mp ?_⟩
  rw [← hYj, ← hXi]
  exact h

end BMSZ.Counting.Hecke
