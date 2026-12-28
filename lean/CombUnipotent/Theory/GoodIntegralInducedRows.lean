import CombUnipotent.Theory.GoodIntegralInducedWeights

/-! # The dual rows at the parabolic target -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open scoped Classical

namespace Induced
open Neutral InductionParameter

def rows (s : Kind) (k : ℕ) (xs : DualPart) : DualPart :=
  (block s k ++ xs).mergeSort (fun a b ↦ decide (a ≥ b))

theorem rows_perm (s : Kind) (k : ℕ) (xs : DualPart) :
    (rows s k xs).Perm (block s k ++ xs) := List.mergeSort_perm _ _

theorem rows_sum (s : Kind) (k : ℕ) (xs : DualPart) :
    (rows s k xs).sum = 2*k + xs.sum := by
  rw [(rows_perm _ _ _).sum_eq,List.sum_append,block_sum]

theorem rows_pos (s : Kind) (k : ℕ) {xs : DualPart} (h : ∀ a ∈ xs, 0 < a) :
    ∀ a ∈ rows s k xs, 0 < a := by
  intro a ha
  rcases List.mem_append.mp ((rows_perm _ _ _).mem_iff.mp ha) with hb | hx
  · exact block_pos s k a hb
  exact h a hx

theorem rows_sorted (s : Kind) (k : ℕ) (xs : DualPart) :
    (rows s k xs).Pairwise (· ≥ ·) := by
  have t : ∀ a b c : ℕ, decide (a ≥ b) = true → decide (b ≥ c) = true →
      decide (a ≥ c) = true := by simp; omega
  have z : ∀ a b : ℕ, (decide (a ≥ b) || decide (b ≥ a)) = true := by simp; omega
  simpa only [rows,decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun a b ↦ decide (a ≥ b)) t z (block s k ++ xs)

end Induced
end BMSZ.Theory.GoodIntegral
