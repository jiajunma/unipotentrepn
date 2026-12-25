import CombUnipotent.CountingProof.BDErase

/-! # The orthogonal step of Counting §10.4

Erase only the initial choice, descend, then restore that choice on the
symplectic side. In a double descent the two middle changes cancel.
-/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ}

theorem bd_cm_selection (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) :
    w ∈ selections dp (cmLabel b) := by
  cases b <;> exact h.step_selection hw

theorem erase_descendCM (w : PPSet) : PPSet.descendCM (w.erase 0) = w.descendCM := by
  ext j; simp [PPSet.mem_descendCM]

def bdNaive (h : OrbitInput (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    Paintings dp (cmLabel b) w :=
  ⟨_,(mem_atSelection _ _ _ _).mp (bd_descent h t.property t.val.isDescent_descended)⟩

noncomputable def bdDescend (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    Paintings dp (cmLabel b) w :=
  (undoCM (bd_cm_orbit h).parity (bd_cm_selection h hw)).symm
    (bdNaive h (undoHead h hw t))

theorem bdDescend_cancel (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    undoCM (bd_cm_orbit h).parity (bd_cm_selection h hw) (bdDescend h hw t) =
      bdNaive h (undoHead h hw t) :=
  Equiv.apply_symm_apply _ _

theorem double_eq (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    cmDescend (bd_cm_orbit h).parity (bd_cm_selection h hw) (bdDescend h hw t) =
      (undoHead h hw t).val.descended.descended := by
  rw [cmDescend,bdDescend_cancel]
  rfl

theorem undoHead_of_absent (h : OrbitInput dp (bdLabel b))
    (hw : w ∈ selections dp (bdLabel b)) (hn : 0 ∉ w) (t : BD dp b w) :
    (undoHead h hw t).val = t.val :=
  undoBD_of_absent (h.of_ordinary t.ordinary_eq.symm).parity
    (by rw [selections_of_ordinary t.ordinary_eq]; exact hw) (bd_orthogonal t.ordinary_eq) hn t.paint

theorem bdDescend_of_absent (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (hn : 0 ∉ w) (t : BD (x :: dp) b w) :
    (bdDescend h hw t).val = t.val.descended := by
  rw [← undoCM_of_absent (bd_cm_orbit h).parity (bd_cm_selection h hw) hn,bdDescend_cancel]
  change (undoHead h hw t).val.descended = _
  rw [undoHead_of_absent h hw hn]

theorem bdDescend_tail (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    t.val.selectedTail = (undoHead h hw t).val.paperTailSymbols :=
  (undoHead_preserves h hw t).2.symm.trans
    (bd_word h (Finset.notMem_erase _ _) (undoHead h hw t).property)

theorem bdDescend_class (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    tailClass t.val = tailClass (undoHead h hw t).val := by
  rw [class_eq_selected t.property,bdDescend_tail h hw]
  rfl

theorem bdDescend_symbol (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    t.val.selectedSymbol = (undoHead h hw t).val.paperTailSymbol := by
  rw [PBP.selectedSymbol,bdDescend_tail h hw]
  rfl

theorem bdDescend_exp (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    t.val.selectedExp = (undoHead h hw t).val.tailExp := by
  rw [PBP.selectedExp,bdDescend_tail h hw]
  rfl

theorem bdDescend_bit (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    t.val.selectedBit = (undoHead h hw t).val.epsilon := by
  simp only [PBP.selectedBit,bdDescend_symbol h hw,
    ← PBP.epsilon_zero_iff_paperTailSymbol_d (bd_tail h (undoHead h hw t).property)]
  split <;> omega

/-- The actual pair (10.8), with a sorted legal D column. -/
def doubleMap (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (t : BD (x :: y :: dp) b w) :
    BD dp b w.descendCM × ColumnD ((x-y)/2) :=
  let a := undoHead h hw t
  let hn := Finset.notMem_erase 0 w
  let u := a.val.isDescent_descended
  let v := a.val.descended.isDescent_descended
  (⟨a.val.descended.descended,by
    rw [← erase_descendCM w]
    exact cm_descent (bd_cm_orbit h) (bd_descent h a.property u) hn v⟩,
    tailColumn a.val (bd_tail h a.property) (bd_numbers h hn a.property u v).1)

theorem doubleMap_first (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (t : BD (x :: y :: dp) b w) :
    (doubleMap h hw t).1.val = (undoHead h hw t).val.descended.descended := by
  simp only [doubleMap]

theorem doubleMap_fst (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (t : BD (x :: y :: dp) b w) :
    (doubleMap h hw t).1.val =
      cmDescend (bd_cm_orbit h).parity (bd_cm_selection h hw) (bdDescend h hw t) := by
  rw [doubleMap_first,double_eq]

theorem doubleMap_tail (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (t : BD (x :: y :: dp) b w) :
    t.val.selectedTail.Perm (doubleMap h hw t).2.val.paperTailSymbols := by
  rw [bdDescend_tail h hw]
  let a := undoHead h hw t
  exact tailColumn_perm (bd_tail h a.property)
    (bd_numbers h (Finset.notMem_erase _ _) a.property a.val.isDescent_descended
      a.val.descended.isDescent_descended).1

end DualPart.Counting
