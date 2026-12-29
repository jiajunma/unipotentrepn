import CombUnipotent.Theory.JAMSNeutralAxis

/-! # Diagonal entries and the two halves of the paired trace -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module Finset

theorem axis_entry_rev {n : ℕ} (l : List ℤ) (i : Fin n) :
    axisEntry n l i.rev = -axisEntry n l i := by
  simp only [axisEntry, Fin.rev_rev, neg_sub]

theorem neutral_axis_trace {f : Family} {n : ℕ} (l : List ℤ) (H : matrixDiagonal f n) :
    Matrix.trace ((neutralAxis f n l).val.val * H.val.val) = ∑ i : Fin n, (axisEntry n l i : ℂ)
      * H.val.val i i := by
  change Matrix.trace (Matrix.diagonal (fun i : Fin n ↦ (axisEntry n l i : ℂ)) * H.val.val) = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

theorem reflected_coordinate_sum {f : Family} {n : ℕ} (hc : classicalSize f n) (d : Fin n → ℂ) (H :
    matrixDiagonal f n) :
    (∑ i : Fin n, d i.rev * H.val.val i i) = -(∑ i : Fin n, d i * H.val.val i i) := by
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ d i.rev * H.val.val i i)]
  simp only [Fin.revPerm_apply, Fin.rev_rev, classical_diagonal_rev hc H.val, mul_neg, Finset.sum_neg_distrib]

theorem leading_functional_sum {f : Family} {n : ℕ} (l : List ℤ) (H : matrixDiagonal f n) :
    (∑ i : Fin n, leadingPart (fun j ↦ (l.getD j.val 0 : ℂ)) i * H.val.val i i) = 2 *
      neutralFunctional f n l H := by
  rw [neutralFunctional_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : i.val < n / 2
  · simp only [leadingPart, if_pos h]
    ring
  · simp only [leadingPart, if_neg h]
    ring

theorem axis_entry_leading {n : ℕ} (l : List ℤ) {i : Fin n} (hi : i.val < n / 2) :
    axisEntry n l i = l.getD i.val 0 := by
  have hrev : ¬ i.rev.val < n / 2 := by
    rw [Fin.val_rev]
    omega
  unfold axisEntry
  rw [if_pos hi, if_neg hrev, sub_zero]

end BMSZ.Theory.Paper.JAMS.Family
