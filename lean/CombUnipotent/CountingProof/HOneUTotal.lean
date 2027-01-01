import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUExpand
import CombUnipotent.CountingProof.HOneUInner
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The total trace is the group order times the character degree. -/
theorem regularDiagonal_total [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) : (∑ i : W, regularDiagonal d X i) = (Nat.card W : ℂ) * X.character 1 := by
  simp_rw [regularDiagonal_sum d X]
  rw [Finset.sum_comm]
  simp_rw [regularDiagonal_weight d X]
  simp

end BMSZ.Counting.Hecke
