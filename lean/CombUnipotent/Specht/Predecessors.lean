import CombUnipotent.Specht.Source

/-! # The signed branching rule as a finite sum on diagrams of arbitrary sizes -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl

namespace Source
variable (S : Source) (col : Bool) (z : ℕ) (P Q : YoungDiagram)

def fits (col : Bool) (T P : YoungDiagram) : Prop :=
  if col then Pieri.Vertical T P else Pieri.Horizontal T P

theorem strip_iff : strip col P Q = if fits col P Q then 1 else 0 := by
  cases col <;> simp [strip,fits,Pieri.row_dim,Pieri.column_dim]

def prior := if z ≤ P.card then (Pieri.level (P.card-z)).filter (fun T ↦ fits col T P) else ∅

theorem mem_prior : Q ∈ prior col z P ↔ Q.card + z = P.card ∧ fits col Q P := by
  unfold prior
  split
  · simp only [mem_filter,Pieri.mem_level]
    exact and_congr_left (fun _ ↦ by omega)
  · simp only [notMem_empty,false_iff]
    omega

theorem prior_sum {a : ℕ} (ha : a+z = P.card) (F : YoungDiagram → ℕ) :
    ∑ T ∈ prior col z P, F T =
      ∑ t : Nat.Partition a, strip col (partitionDiagram t) P * F (partitionDiagram t) := by
  rw [prior,ite_eq_left (by omega),show P.card-z = a by omega,sum_filter,Pieri.level,
    sum_image partitionDiagram_injective.injOn]
  simp only [strip_iff,ite_mul,one_mul,zero_mul]

theorem append_right :
    (S.append col true z).mult P Q = ∑ T ∈ prior col z Q, S.mult P T := by
  by_cases hr : P.card + Q.card = (S.append col true z).rank
  · let f := (S.append col true z).chart hr
    rw [mult_eq _ _ _ f (part P) (part Q) (part_eq _) (part_eq _)]
    by_cases h : z ≤ Q.card
    · let b := Q.card-z
      have hb : b+z = Q.card := Nat.sub_add_cancel h
      have hk : P.card + b = S.rank := by rw [rank_append] at hr; omega
      let d : Fin b ⊕ Fin z ≃ Fin Q.card := Fintype.equivOfCardEq (by simpa using hb)
      rw [prior_sum col z Q hb (S.mult P)]
      refine (right_rule S.incl S.χ col (S.chart hk) d f (part P) (part Q)).trans ?_
      apply sum_congr rfl
      intro u _
      rw [part_eq,mult_eq _ _ _ (S.chart hk) (part P) u (part_eq _) rfl]
    · rw [prior,ite_eq_right h,sum_empty]
      exact short_rule S.incl S.χ col true f (part P) (part Q) (Nat.lt_of_not_ge h)
  · rw [mult_zero _ _ _ hr]
    symm
    apply sum_eq_zero
    intro T ht
    have := ((mem_prior _ _ _ _).mp ht).1
    rw [rank_append] at hr
    exact mult_zero S P T (by omega)

theorem append_left :
    (S.append col false z).mult P Q = ∑ T ∈ prior col z P, S.mult T Q := by
  by_cases hr : P.card + Q.card = (S.append col false z).rank
  · let f := (S.append col false z).chart hr
    rw [mult_eq _ _ _ f (part P) (part Q) (part_eq _) (part_eq _)]
    by_cases h : z ≤ P.card
    · let a := P.card-z
      have ha : a+z = P.card := Nat.sub_add_cancel h
      have hk : a + Q.card = S.rank := by rw [rank_append] at hr; omega
      let d : Fin a ⊕ Fin z ≃ Fin P.card := Fintype.equivOfCardEq (by simpa using ha)
      rw [prior_sum col z P ha (fun T ↦ S.mult T Q)]
      refine (left_rule S.incl S.χ col (S.chart hk) d f (part P) (part Q)).trans ?_
      apply sum_congr rfl
      intro u _
      rw [part_eq,mult_eq _ _ _ (S.chart hk) u (part Q) rfl (part_eq _)]
    · rw [prior,ite_eq_right h,sum_empty]
      exact short_rule S.incl S.χ col false f (part P) (part Q) (Nat.lt_of_not_ge h)
  · rw [mult_zero _ _ _ hr]
    symm
    apply sum_eq_zero
    intro T ht
    have := ((mem_prior _ _ _ _).mp ht).1
    rw [rank_append] at hr
    exact mult_zero S T Q (by omega)

end Source

end BMSZ.Counting.Wreath
