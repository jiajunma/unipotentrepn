import CombUnipotent.Specht.ExtraStrip

/-! # Transfer of the signed Pieri rule to the first block -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots Sum OAI.Saxl
variable {a b z n : ℕ} {K : Type} [Fintype K]

theorem swapped_trace (e : Fin a ⊕ Fin b ≃ K) (f : Fin b ⊕ Fin a ≃ K)
    (p : Nat.Partition a) (q : Nat.Partition b) (g : SignedPerm K) :
    (label f q p).character g = parity g * (label e p q).character g :=
  (congrFun (switch_label e f p q).symm g).trans (char_twist _ _ _)

variable (e : Fin a ⊕ Fin b ≃ K) (d : Fin a ⊕ Fin z ≃ Fin n)
  (col : Bool) (p : Nat.Partition n) (q : Nat.Partition b)
  (g : SignedPerm K) (f : Fin n ⊕ Fin b ≃ K ⊕ Fin z)

theorem switched_mean :
    mean (fun y ↦ (label f p q).character (blocks (g,y)) * factor col false y) =
      parity g * mean (fun y ↦
        (label ((sumComm _ _).trans f) q p).character (blocks (g,y)) * factor col true y) := by
  rw [← mean_mul]
  refine congrArg mean (funext fun y ↦ ?_)
  rw [swapped_trace f,blocks_parity,factor_neg,factor_pos]
  symm
  calc
    _ = (parity g * parity g) * (parity y * parity y) *
        ((label f p q).character (blocks (g,y)) * ordinary col y.π) := by ring
    _ = _ := by rw [parity_sq,parity_sq,one_mul,one_mul]

theorem left_short (h : n < z) :
    mean (fun y ↦ (label f p q).character (blocks (g,y)) * factor col false y) = 0 := by
  rw [switched_mean,extra_short _ _ _ _ _ h,mul_zero]

include d in
theorem left_strip :
    mean (fun y ↦ (label f p q).character (blocks (g,y)) * factor col false y) =
    ∑ u : Nat.Partition a, (strip col (partitionDiagram u) (partitionDiagram p) : ℂ) *
      (label e u q).character g := by
  rw [switched_mean,right_strip ((sumComm _ _).trans e) d,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_left_comm,← swapped_trace _ e]

end BMSZ.Counting.Wreath
