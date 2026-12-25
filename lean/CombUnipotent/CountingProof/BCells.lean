import CombUnipotent.CountingProof.SwapBStep

/-! # The descended painting agrees cell for cell with Counting §10.4, type B -/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x i j : ℕ}

theorem bdDescend_shapes (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    (bdDescend h hw t).val.P.shape = t.val.descended.P.shape ∧
    (bdDescend h hw t).val.Q.shape = t.val.descended.Q.shape := by
  have ht := (bdDescend h hw t).property
  have hs := (mem_atSelection _ _ _ _).mp
    (bd_descent h t.property t.val.isDescent_descended)
  exact ⟨ht.2.1.trans hs.2.1.symm,ht.2.2.trans hs.2.2.symm⟩

theorem undoHead_B (h : OrbitInput dp (bdLabel true)) (hw : w ∈ selections dp (bdLabel true))
    (hz : 0 ∈ w) (t : BD dp true w) (hb : PBP.IsB t.val.γ) :
    (undoHead h hw t).val = (SwapB.equiv hb (swapB_first hb dp hz) t.paint).val := by
  have ha : w ∈ selections dp t.val.γ := by rw [selections_of_ordinary t.ordinary_eq]; exact hw
  change (undoBD (h.of_ordinary t.ordinary_eq.symm).parity ha (bd_orthogonal t.ordinary_eq)
    t.paint).val = _
  rw [undoBD,dite_eq_left hz,dite_eq_left hb]

theorem restoreM (h : OrbitInput (x :: dp) (bdLabel true))
    (hw : w ∈ selections (x :: dp) (bdLabel true)) (hz : 0 ∈ w) (t : BD (x :: dp) true w)
    (i j : ℕ) :
    (bdDescend h hw t).val.P.paint i j =
      (if j = 0 then ((undoHead h hw t).val.descended.Q.paint i j).translateM
       else (undoHead h hw t).val.descended.P.paint i j) ∧
    (bdDescend h hw t).val.Q.paint i j =
      (if j = 0 then ((undoHead h hw t).val.descended.P.paint i j).translateM
       else (undoHead h hw t).val.descended.Q.paint i j) := by
  have e : bdDescend h hw t =
      SwapM.move (swapM_first dp hz).symm (bdNaive h (undoHead h hw t)) := by
    rw [bdDescend,undoCM,dite_eq_left hz]
    rfl
  rw [e]
  constructor
  · simpa only [Finset.mem_singleton] using!
      SwapM.move_P (swapM_first dp hz).symm (bdNaive h (undoHead h hw t)) i j
  · simpa only [Finset.mem_singleton] using!
      SwapM.move_Q (swapM_first dp hz).symm (bdNaive h (undoHead h hw t)) i j

theorem B_cells (h : OrbitInput (x :: dp) (bdLabel true))
    (hw : w ∈ selections (x :: dp) (bdLabel true)) (t : BD (x :: dp) true w) (i j : ℕ) :
    ((i,j) ∈ (bdDescend h hw t).val.P.shape →
      (bdDescend h hw t).val.P.paint i j = t.val.countingLB w i j) ∧
    ((i,j) ∈ (bdDescend h hw t).val.Q.shape →
      (bdDescend h hw t).val.Q.paint i j = t.val.countingRB w i j) := by
  have hb := ((bd_cases t.ordinary_eq).resolve_right (by simp)).2
  by_cases hz : 0 ∈ w
  · have ha : w ∈ selections (x :: dp) t.val.γ := by
      rw [selections_of_ordinary t.ordinary_eq]; exact hw
    have hl := (B_short_iff hb ha (mem_bdList.mp t.property).2).mpr hz
    have ht := ((mem_atSelection _ _ _ _).mp (mem_bdList.mp t.property).2).2
    rw [ht.1,ht.2] at hl
    obtain ⟨hp,hq⟩ := bdDescend_shapes h hw t
    have hs := SwapB.output hb t.paint
    obtain ⟨he,hf⟩ := restoreM h hw hz t i j
    rw [undoHead_B h hw hz t hb] at he hf
    constructor
    · intro hi
      rw [hp] at hi
      change (i,j) ∈ t.paint.val.descended.P.shape at hi
      rw [hs.1] at hi
      have hm := YoungDiagram.mem_iff_lt_colLen.mp hi
      exact he.trans (SwapB.left_cell hb (swapB_first hb _ hz) hz t.paint hm).symm
    · intro hi
      rw [hq] at hi
      change (i,j) ∈ t.paint.val.descended.Q.shape at hi
      rw [hs.2] at hi
      have hm := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_shiftLeft.mp hi)
      exact hf.trans (SwapB.right_cell hb (swapB_first hb _ hz) hz hl t.paint hm).symm
  · obtain ⟨he,hf⟩ := PBP.countingB_absent hb hz i j
    rw [bdDescend_of_absent h hw hz,he,hf]
    exact ⟨t.val.isDescent_descended.paintP i j,t.val.isDescent_descended.paintQ i j⟩

end DualPart.Counting
