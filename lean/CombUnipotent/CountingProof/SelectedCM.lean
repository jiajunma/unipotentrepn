import CombUnipotent.CountingProof.SelectedRecurrence

/-!
# Proposition 10.12 for the actual descended selection

The strict test uses the primitive set, independent of the selection.
For a singleton C row the second row is missing and the test is false.
The only term in the descended empty D diagram belongs to the d class.
-/

namespace DualPart

open SignatureCounts

variable {dp : DualPart} {w : PPSet} {x y : ℕ} {b : Bool}

def cmLabel (b : Bool) : RootType := if b then .M else .C

theorem cm_orbit_tail (h : OrbitInput (x :: dp) (cmLabel b)) : OrbitInput dp (bdLabel b) := by
  cases b <;> exact h.tail

theorem cm_selection (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    w.descendCM ∈ selections dp (bdLabel b) := by
  cases b <;> exact h.step_selection hw

theorem countsCM_C_all (h : OrbitInput dp .C) (hw : w ∈ selections dp .C) (u : Exponent) :
    coeff (signatureTerms dp .C w) u =
      if (specialSize dp .C,specialSize dp .C) = u then countsCM false dp else 0 := by
  have he : ∅ ∈ selections dp .C := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hn : dp ≠ [] := by
    intro hd
    have hl := h.length_C rfl
    simp [hd] at hl
  rw [signatureTerms_coeff,prop_10_2_C h.parity hw,← signatureTerms_coeff]
  exact countsCM_C_coeff h.sorted (fun r hr ↦ Nat.odd_iff.mpr (h.row_mod r hr)) hn he
    (Finset.empty_subset _) u

theorem countsCM_all (h : OrbitInput dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b)) :
    Fintype.card (Paintings dp (cmLabel b) w) = countsCM b dp := by
  cases b with
  | false =>
    have he := countsCM_C_all h hw (specialSize dp .C,specialSize dp .C)
    rw [signatureTerms_CM (.inl rfl) h.parity hw,ite_eq_left rfl,ite_eq_left rfl] at he
    exact he
  | true =>
    have he := countsCM_M_coeff h.sorted (fun r hr ↦ Nat.even_iff.mpr (h.row_mod r hr))
      h.positive hw (specialSize dp .M,specialSize dp .M)
    rw [signatureTerms_CM (.inr rfl) h.parity hw,ite_eq_left rfl,ite_eq_left rfl] at he
    exact he

theorem countsCM_first (h : OrbitInput (x :: dp) (cmLabel b)) :
    countsCM b (x :: dp) =
      readCM (decide (0 ∈ primitivePairs (x :: dp) (cmLabel b))) (recurse b dp) := by
  have hi := mem_primitivePairs_of_goodParity h.parity 0
  have hr := h.regular
  have hp := h.head_pos
  cases dp with
  | nil =>
    cases b <;> simp [cmLabel,RootType.pairStart,row,hr,oddRows,hp] at hi <;> simp [countsCM,cmLabel,hi]
  | cons y ys =>
    have hy := h.tail.head_pos
    cases b <;> simp [cmLabel,RootType.pairStart,row,hr,oddRows,hy] at hi <;> simp [countsCM,cmLabel,hi]

theorem readCM_selected (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (strict : Bool) : readCM strict (byTail dp b w) = readCM strict (recurse b dp) := by
  rw [readCM,readCM,evaluate_one,evaluate_one]
  split
  · exact (byTail_recurse_all h hw).length_eq
  · exact ((prop_10_11_all h hw .DD).append (prop_10_11_all h hw .RC)).length_eq

theorem prop_10_12_all (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    Fintype.card (Paintings (x :: dp) (cmLabel b) w) =
      readCM (decide (0 ∈ primitivePairs (x :: dp) (cmLabel b))) (byTail dp b w.descendCM) := by
  rw [countsCM_all h hw,countsCM_first h,readCM_selected (cm_orbit_tail h) (cm_selection h hw)]

end DualPart
