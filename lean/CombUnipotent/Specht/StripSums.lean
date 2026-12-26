import CombUnipotent.Specht.StripCommutation

/-! # Pieri sums and the dimension test for one-box branching -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

theorem previous_as_down (h : R.card = n+1) : previous R = down R n := by
  ext Q
  simp [h]

theorem switch_sum (X Y : Finset YoungDiagram) (p : YoungDiagram → YoungDiagram → Prop)
    [DecidableRel p] (d : YoungDiagram → ℕ) :
    (∑ R ∈ X, ∑ Q ∈ Y.filter (p R), d Q) =
      ∑ Q ∈ Y, #(X.filter fun R ↦ p R Q) * d Q := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro Q _
  rw [← Nat.cast_id (#(X.filter fun R ↦ p R Q)),← sum_boole, sum_mul]
  simp

theorem commute (P : YoungDiagram) (n : ℕ) (d : YoungDiagram → ℕ) :
    (∑ R ∈ up P (n+1), ∑ Q ∈ previous R, d Q) =
    (∑ S ∈ previous P, ∑ Q ∈ up S n, d Q) + ∑ Q ∈ up P n, d Q := by
  have e (R) (hr : R ∈ up P (n+1)) := previous_as_down (mem_up.mp hr).1
  rw [sum_congr rfl (fun R hr ↦ congrArg (fun X : Finset YoungDiagram ↦ ∑ Q ∈ X, d Q) (e R hr))]
  change (∑ R ∈ up P (n+1), ∑ Q ∈ (level n).filter (fun Q ↦ Horizontal Q R), d Q) =
    (∑ S ∈ previous P, ∑ Q ∈ (level n).filter (Horizontal S), d Q) +
      ∑ Q ∈ (level n).filter (Horizontal P), d Q
  rw [switch_sum _ _ (fun R Q ↦ Horizontal Q R),switch_sum _ _ Horizontal,
    sum_filter (Horizontal P),← sum_add_distrib]
  refine sum_congr rfl fun Q hq ↦ ?_
  change #(corners P Q n) * _ = _
  rw [corner_rule P (mem_level.mp hq),add_mul]
  simp

/-- The only numerical input is the branching recurrence at smaller levels. -/
def BranchingThrough (d : YoungDiagram → ℕ) (n : ℕ) :=
  ∀ P : YoungDiagram, 0 < P.card → P.card ≤ n → d P = ∑ S ∈ previous P, d S

theorem weighted_step {d : YoungDiagram → ℕ} (h : BranchingThrough d n)
    (ih : ∀ P : YoungDiagram, P.card ≤ n → (∑ R ∈ up P n, d R) = n.choose P.card * d P)
    (hp : P.card ≤ n) :
    (∑ R ∈ up P (n+1), ∑ Q ∈ previous R, d Q) = (n+1).choose P.card * d P := by
  rw [commute,ih P hp]
  by_cases hz : P.card = 0
  · have he : previous P = ∅ := eq_empty_of_forall_notMem fun S hs ↦ by
      have := (mem_previous.mp hs).1
      omega
    simp [he,hz]
  have hp' := Nat.pos_of_ne_zero hz
  rw [Nat.choose_succ_left _ _ hp',add_mul]
  congr 1
  conv => rhs; rhs; rw [h P hp' hp]
  rw [mul_sum]
  refine sum_congr rfl fun S hs ↦ ?_
  have := (mem_previous.mp hs).1
  rw [ih S (by omega),show P.card - 1 = S.card by omega]

theorem weighted_pieri {d : YoungDiagram → ℕ} (h : BranchingThrough d n) (hp : P.card ≤ n) :
    (∑ R ∈ up P n, d R) = n.choose P.card * d P := by
  induction n generalizing P with
  | zero =>
    rw [← show P.card = 0 by omega]
    simp
  | succ n ih =>
    by_cases he : P.card = n+1
    · rw [← he]
      simp
    have h' : BranchingThrough d n := fun S hs hsn ↦ h S hs (by omega)
    refine Eq.trans ?_ (weighted_step h' (fun S ↦ ih (P := S) h') (by omega : P.card ≤ n))
    exact sum_congr rfl fun R hr ↦
      h R (by rw [(mem_up.mp hr).1]; omega) (mem_up.mp hr).1.le

theorem one_box_sum {d : YoungDiagram → ℕ} (h : BranchingThrough d n) (hp : P.card = n) :
    (∑ R ∈ up P (n+1), ∑ Q ∈ previous R, d Q) = (n+1) * d P := by
  rw [weighted_step h (fun _ ↦ weighted_pieri h) hp.le, hp, Nat.choose_succ_self_right]

end BMSZ.Counting.Pieri
