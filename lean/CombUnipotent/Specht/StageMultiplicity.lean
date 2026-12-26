import CombUnipotent.Specht.StageAcross

/-! # Stage multiplicities at fixed sizes before summing over parameters -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Source

variable (col : Bool) (P Q : YoungDiagram)

def quietEquiv : Unit ≃ Slice col .absent () P Q where
  toFun _ := quiet col P Q
  invFun _ := ()
  left_inv _ := rfl
  right_inv x := (quiet_unique x).symm

@[instance_reducible] def sliceEnum (m : Layout) (k : m.Size) (P Q : YoungDiagram) :
    Fintype (Slice col m k P Q) := by
  cases m with
  | absent =>
    rcases k with ⟨⟩
    exact Fintype.ofEquiv _ (quietEquiv col P Q)
  | same side =>
    rcases k with ⟨a,b⟩
    cases side
    · exact Fintype.ofEquiv _ (leftTwice col a b P Q)
    · exact Fintype.ofEquiv _ (rightTwice col a b P Q)
  | across r => exact Fintype.ofEquiv _ (acrossEquiv col r k P Q)

variable (S : Source)

def below {m : Layout} {k : m.Size} (x : Slice col m k P Q) :=
  S.mult x.val.left.start x.val.right.start

theorem stage_sum (m : Layout) (k : m.Size) [Fintype (Slice col m k P Q)] :
    (m.attach S col k).mult P Q = ∑ x : Slice col m k P Q, below col P Q S x := by
  cases m with
  | absent =>
    rcases k with ⟨⟩
    rw [← Equiv.sum_comp (quietEquiv col P Q),Fintype.sum_unique]
    rfl
  | same side =>
    rcases k with ⟨a,b⟩
    cases side
    · rw [← Equiv.sum_comp (leftTwice col a b P Q),Fintype.sum_sigma]
      change ((S.append col false a).append col false b).mult P Q =
        ∑ u : ↥(prior col b P), ∑ t : ↥(prior col a u.val), S.mult t.val Q
      rw [append_left]
      simp_rw [append_left]
      rw [← sum_finset_coe]
      exact sum_congr rfl fun u _ ↦ (sum_finset_coe (fun t ↦ S.mult t Q) _).symm
    · rw [← Equiv.sum_comp (rightTwice col a b P Q),Fintype.sum_sigma]
      change ((S.append col true a).append col true b).mult P Q =
        ∑ u : ↥(prior col b Q), ∑ t : ↥(prior col a u.val), S.mult P t.val
      rw [append_right]
      simp_rw [append_right]
      rw [← sum_finset_coe]
      exact sum_congr rfl fun u _ ↦ (sum_finset_coe (S.mult P) _).symm
  | across r =>
    rw [← Equiv.sum_comp (acrossEquiv col r k P Q)]
    change (S.ordinaryBlock col k).mult P Q =
      ∑ x : Across col k P Q, S.mult (acrossStage r x).val.left.start (acrossStage r x).val.right.start
    simp_rw [across_left,across_right]
    rw [ordinary_sum,Fintype.sum_sigma]
    apply sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type,two,append_right]
    simp_rw [append_left]
    rw [← sum_finset_coe]
    exact sum_congr rfl fun u _ ↦ (sum_finset_coe (fun t ↦ S.mult t u.val) _).symm

/-- Each summand is indexed by a pair of predecessor chains and a
multiplicity index for the previous inducing data. -/
def stageEquiv (m : Layout) (k : m.Size) :
    Fin ((m.attach S col k).mult P Q) ≃
      Σ x : Slice col m k P Q, Fin (S.mult x.val.left.start x.val.right.start) := by
  let := sliceEnum col m k P Q
  refine Fintype.equivOfCardEq ?_
  simp only [Fintype.card_fin,Fintype.card_sigma]
  exact stage_sum col P Q S m k

end BMSZ.Counting.Wreath
