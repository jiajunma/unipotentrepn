import CombUnipotent.CountingProof.OddTail
import CombUnipotent.CountingProof.SelectedB

/-!
# Proposition 10.11 with the original selection on both sides

In the recursive expression the smaller orbit carries exactly the
selection obtained by descending the original one twice.
-/

namespace DualPart

open BMSZ.Orbit SignatureCounts
variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ} {γ : RootType}

theorem byTail_D_perm (hg : GoodParity dp .D) (hw : w ∈ selections dp .D) (c : TailClass) :
    ((byTail dp false w).get c).Perm ((byTail dp false ∅).get c) :=
  (classified_perm (pairShiftD hg hw) (pairShiftD_signature hg hw)
    (pairShiftD_class hg hw) c).symm

theorem byTail_perm (hg : GoodParity dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (c : TailClass) : ((byTail dp b w).get c).Perm ((byTail dp b ∅).get c) := by
  cases b with
  | false => exact byTail_D_perm hg hw c
  | true => exact byTail_B_perm dp w c

theorem prop_10_11_all (h : OrbitInput dp (bdLabel b))
    (hw : w ∈ selections dp (bdLabel b)) (c : TailClass) :
    ((byTail dp b w).get c).Perm ((recurse b dp).get c) := by
  apply (byTail_perm h.parity hw c).trans
  rw [byTail_eq,← part_terms]
  exact bd_recovers h c

theorem checkRecurrence_all (h : OrbitInput dp (bdLabel b)) : checkRecurrence dp b = true := by
  rw [checkRecurrence_iff,h.regular]
  exact fun _ hw c u ↦ (prop_10_11_all h hw c).count_eq u

theorem OrbitInput.step_selection (h : OrbitInput (x :: dp) γ)
    (hw : w ∈ selections (x :: dp) γ) :
    w.descend γ ∈ selections dp γ.dualDescent := by
  have he := descend_mem_selections (δ := γ.dualDescent) hw (Or.inl rfl)
  rw [h.regular] at he
  exact he

theorem OrbitInput.double_selection (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) :
    w.descendCM ∈ selections dp (bdLabel b) := by
  have he := h.tail.step_selection (h.step_selection hw)
  cases b <;> exact he

theorem byTail_recurse_all (h : OrbitInput dp (bdLabel b))
    (hw : w ∈ selections dp (bdLabel b)) :
    (byTail dp b w).all.Perm (recurse b dp).all :=
  ((prop_10_11_all h hw .DD).append (prop_10_11_all h hw .RC)).append (prop_10_11_all h hw .SS)

theorem byTail_recovers (h : OrbitInput dp (bdLabel b))
    (hw : w ∈ selections dp (bdLabel b)) : Recovers (bdList dp b w) (recurse b dp) := by
  intro c
  rw [part_terms,← byTail_eq]
  exact prop_10_11_all h hw c

/-- The strict and equal-row branches with the corrected diagonal shift
y-1. All three lists agree up to permutation, retaining each occurrence. -/
theorem prop_10_11_step (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (c : TailClass) :
    ((byTail (x :: y :: dp) b w).get c).Perm
      ((step ((x-y)/2+1) (y-1) (decide (first dp < y)) (byTail dp b w.descendCM)).get c) := by
  apply (prop_10_11_all h hw c).trans
  rw [recurse_pair,step_get,step_get]
  have hh := bd_rest h
  have hs := h.double_selection hw
  symm
  split
  · exact product_perm (byTail_recurse_all hh hs) _ _
  · exact (product_perm (prop_10_11_all hh hs .DD) _ _).append
      (product_perm (prop_10_11_all hh hs .RC) _ _)

theorem prop_10_11_evaluate {R : Type*} [CommSemiring R]
    (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (c : TailClass) (a d : R) :
    evaluate ((byTail (x :: y :: dp) b w).get c) a d =
      evaluate ((step ((x-y)/2+1) (y-1) (decide (first dp < y))
        (byTail dp b w.descendCM)).get c) a d :=
  ((prop_10_11_step h hw c).map _).sum_eq

end DualPart
