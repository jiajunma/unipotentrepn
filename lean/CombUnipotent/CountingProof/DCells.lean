import CombUnipotent.CountingProof.SwapDStep

/-! # Counting §10.4, both D corrections on the actual shapes -/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts OddSwap

variable {dp : DualPart} {w : PPSet} {x : ℕ}

def BD.dPaint (t : BD dp false w) : Paintings dp .D w :=
  ⟨t.val,(mem_atSelection dp .D w t.val).mp t.property⟩

theorem undoBD_D (hg : GoodParity dp .D) (hw : w ∈ selections dp .D)
    (hz : 0 ∈ w) (t : Paintings dp .D w) :
    (undoBD hg hw (Or.inr rfl) t).val = ((exchangeD hg hw hz).equivD t).val := by
  rw [undoBD,dite_eq_left hz,dite_eq_right (by simp [PBP.IsB])]

theorem undoHead_D (h : OrbitInput dp (bdLabel false)) (hw : w ∈ selections dp (bdLabel false))
    (hz : 0 ∈ w) (t : BD dp false w) :
    (undoHead h hw t).val = ((exchangeD h.parity hw hz).equivD t.dPaint).val := by
  let f : BD.Change dp false w (w.erase 0) := fun γ ho ↦
    undoBD (h.of_ordinary ho.symm).parity
      (by rw [selections_of_ordinary ho]; exact hw) (bd_orthogonal ho)
  have ho : ordinary .D = ordinary (bdLabel false) := rfl
  change (BD.applyChange f (BD.pack ho t.dPaint)).val = _
  rw [BD.apply_pack]
  exact undoBD_D (dp := dp) (w := w) h.parity hw hz t.dPaint

theorem D_shapes (h : OrbitInput (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) :
    (shapes dp .C w).1 = (shapes (x :: dp) .D w).1.shiftLeft ∧
    (shapes dp .C w).2 = (shapes (x :: dp) .D w).2 := by
  have ht : t.val.γ = .D ∧ t.val.P.shape = (shapes (x :: dp) .D w).1 ∧
      t.val.Q.shape = (shapes (x :: dp) .D w).2 := t.dPaint.property
  have hd := t.val.isDescent_descended
  have hs := (mem_atSelection _ _ _ _).mp (bd_descent h t.property hd)
  simp only [cmLabel,Bool.false_eq_true,↓reduceIte,hd.shapeP,hd.shapeQ,
    PBP.nextShapeP,PBP.nextShapeQ,ht.1,ht.2.1,ht.2.2,PBP.descentSide] at hs
  exact ⟨hs.2.1.symm,hs.2.2.symm⟩

theorem restoreC (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (hz : 0 ∈ w) (t : BD (x :: dp) false w) :
    bdDescend h hw t =
      shapeShiftCEquiv (shapeShiftC_rel (dp := dp) (wp := w) h.tail.parity (h.step_selection hw) hz)
        (bdNaive h (undoHead h hw t)) := by
  rw [bdDescend,undoCM,dite_eq_left hz]
  rfl

theorem D_has23_iff (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) :
    t.val.has23_D ↔ 0 ∈ w := by
  by_cases hz : 0 ∈ w
  · exact iff_of_true ((exchangeD h.parity hw hz).has23 t.dPaint) hz
  obtain ⟨_,e,f⟩ := D_heights (dp := x :: dp) (τ := t.val) t.property hz
  have hh := row_le (x :: dp) (show 2 ≤ 3 by decide)
  exact iff_of_false (by unfold PBP.has23_D; omega) hz

theorem D_cells (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) (i j : ℕ) :
    ((i,j) ∈ (bdDescend h hw t).val.P.shape →
      (bdDescend h hw t).val.P.paint i j = t.val.fullDescentPaintL_DC i j) ∧
    ((i,j) ∈ (bdDescend h hw t).val.Q.shape →
      (bdDescend h hw t).val.Q.paint i j = t.val.fullDescentPaintR_DC i j) := by
  by_cases hz : 0 ∈ w
  · let r := exchangeD h.parity hw hz
    let g := shapeShiftC_rel (dp := dp) (wp := w) h.tail.parity (h.step_selection hw) hz
    let u : Paintings dp .C (w.erase 0) := bdNaive h (undoHead h hw t)
    have hs : u.val = (r.equivD t.dPaint).val.descended := congrArg PBP.descended (undoHead_D h hw hz t)
    have hv := (D_shapes h (undoHead h hw t)).2
    have hv' := (D_shapes h t).2
    have hg : (shapes dp .C (w.erase 0)).2.colLen 0 = high (x :: dp) .D 0 :=
      (congrArg (fun Q : YoungDiagram ↦ Q.colLen 0) hv).trans r.dstQ
    have hg' : (shapes dp .C w).2.colLen 0 = low (x :: dp) .D 0 :=
      (congrArg (fun Q : YoungDiagram ↦ Q.colLen 0) hv').trans r.srcQ
    have hp : (bdDescend h hw t).val.P.shape = (shapes dp .C w).1 := (bdDescend h hw t).property.2.1
    have hq : (bdDescend h hw t).val.Q.shape = (shapes dp .C w).2 := (bdDescend h hw t).property.2.2
    rw [hp,hq,(D_shapes h t).1,hv',YoungDiagram.mem_shiftLeft,restoreC h hw hz]
    exact ⟨fun hi ↦ r.selected_left t.dPaint u hs g hg hg' (YoungDiagram.mem_iff_lt_colLen.mp hi),
      fun hi ↦ r.selected_right t.dPaint u hs g hv' (YoungDiagram.mem_iff_lt_colLen.mp hi)⟩
  · have hd : t.val.γ = .D := t.dPaint.property.1
    have ht := t.val.isDescent_descended
    have hn : ¬ t.val.has23_D := mt (D_has23_iff h hw t).mp hz
    rw [bdDescend_of_absent h hw hz]
    constructor
    · intro hi
      rw [ht.paintP i j hi,PBP.nextPaintP_D_eq_full hd hn]
    · intro hi
      rw [ht.paintQ i j hi,PBP.nextPaintQ,hd]
      rfl

end DualPart.Counting
