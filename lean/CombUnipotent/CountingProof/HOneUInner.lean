import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUTrace
import CombUnipotent.CountingProof.HOneUIdentity
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Sum the weighted diagonal for one group element. -/
theorem regularDiagonal_weight [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) (g : W) :
    (∑ i : W, X.character g⁻¹ * regularEntry d (1, g) i i) = if g = 1 then (Nat.card W : ℂ) * X.character 1 else 0 := by
  rw [← Finset.mul_sum, ← doubleAction_right_trace d g,
    doubleAction_right_trace_eq]
  by_cases h : g = 1
  · subst g
    simp [mul_comm]
  · simp [h]

end BMSZ.Counting.Hecke
