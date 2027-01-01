import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneFMean
import CombUnipotent.CountingProof.HOneQRight
import CombUnipotent.CountingProof.HOneQFormula
import CombUnipotent.CountingProof.HOneUExpand
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The weighted diagonal on the quotient retains just the component coordinates. -/
theorem rightDiagonal_weight [Fintype W] [FiniteDimensional ℂ V]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) (o : W) (i : W) :
    (∑ g : W, rightDiagonal d o g i * X.character g⁻¹) =
      if i ∈ regularCell d o then regularDiagonal d X i else 0 := by
  by_cases h : i ∈ regularCell d o
  · have h' : i ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) d o := h
    rw [if_pos h, regularDiagonal_sum]
    refine Finset.sum_congr rfl ?_
    intro g hg
    rw [rightDiagonal_eq, if_pos h']
    exact mul_comm _ _
  · have h' : i ∉ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) d o := h
    rw [if_neg h]
    apply Finset.sum_eq_zero
    intro g hg
    rw [rightDiagonal_eq, if_neg h', zero_mul]

end BMSZ.Counting.Hecke
