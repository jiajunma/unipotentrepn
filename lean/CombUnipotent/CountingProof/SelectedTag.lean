import CombUnipotent.CountingProof.CMDescent

/-! # Reading the metaplectic descent tag in Counting (10.3)–(10.6)

The test in (10.5) is applied to the argument of naive descent. When the first
pair is selected, that argument is the inverse shift of the given painting.
All column tests below are on cells of the *original* painting. -/

namespace DualPart.Counting

variable {dp : DualPart} {w : PPSet}

/-- Occurrence in the first column, including the empty column convention. -/
def firstHas (D : PaintedYoungDiagram) (x : DRCSymbol) : Prop :=
  ∃ i : ℕ, (i, 0) ∈ D.shape ∧ D.paint i 0 = x

/-- The two possible tags in (10.5), before any change of shape. -/
theorem naiveM_tag {τ : PBP} (hm : τ.γ = .M) :
    (τ.descended.γ = .Bminus ↔ firstHas τ.P .c) ∧
    (τ.descended.γ = .Bplus ↔ ¬ firstHas τ.P .c) := by
  have he : (τ.P.shape.cells.filter
      (fun z ↦ z.2 = 0 ∧ τ.P.paint z.1 z.2 = .c)).Nonempty ↔ firstHas τ.P .c := by
    constructor
    · rintro ⟨⟨i,j⟩,h⟩
      obtain ⟨hi,rfl,hc⟩ := Finset.mem_filter.mp h
      exact ⟨i,(YoungDiagram.mem_cells _).mp hi,hc⟩
    · rintro ⟨i,hi,hc⟩
      exact ⟨(i,0),Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hi,rfl,hc⟩⟩
  rw [τ.isDescent_descended.label, PBP.nextType, dite_eq_left hm, PBP.descentType_M]
  rw [← he]
  split <;> simp_all

variable (hg : GoodParity dp .M) (hw : w ∈ selections dp .M) (t : Paintings dp .M w)

/-- Inverse (10.3)–(10.4) exchanges the two first-column tests. -/
theorem undoCM_M_first (hz : 0 ∈ w) :
    (firstHas (undoCM (b := true) hg hw t).val.P .c ↔ firstHas t.val.Q .d) ∧
    (firstHas (undoCM (b := true) hg hw t).val.Q .d ↔ firstHas t.val.P .c) := by
  unfold undoCM
  rw [dite_eq_left hz]
  let r := swapM_first dp hz
  change (firstHas (SwapM.move r t).val.P .c ↔ firstHas t.val.Q .d) ∧
    (firstHas (SwapM.move r t).val.Q .d ↔ firstHas t.val.P .c)
  simp [firstHas, SwapM.move_P, SwapM.move_Q, DRCSymbol.translateM_eq_c_iff,
    DRCSymbol.translateM_eq_d_iff, (SwapM.move r t).property.2.1, (SwapM.move r t).property.2.2,
    t.property.2.1, t.property.2.2, r.left, r.right]

/-- Selected first pair. The criterion on the original painting uses Q. -/
theorem cmDescend_M_selected (hz : 0 ∈ w) :
    ((cmDescend (b := true) hg hw t).γ = .Bminus ↔ firstHas t.val.Q .d) ∧
    ((cmDescend (b := true) hg hw t).γ = .Bplus ↔ ¬ firstHas t.val.Q .d) := by
  have h := naiveM_tag (τ := (undoCM (b := true) hg hw t).val)
    (undoCM (b := true) hg hw t).property.1
  rw [(undoCM_M_first hg hw t hz).1] at h
  exact h

/-- Unselected first pair. The criterion on the original painting uses P. -/
theorem cmDescend_M_absent (hz : 0 ∉ w) :
    ((cmDescend (b := true) hg hw t).γ = .Bminus ↔ firstHas t.val.P .c) ∧
    ((cmDescend (b := true) hg hw t).γ = .Bplus ↔ ¬ firstHas t.val.P .c) := by
  rw [cmDescend_of_absent (b := true) hg hw hz t]
  exact naiveM_tag t.property.1

/-- Exactly when (10.5) applied directly to the input gives the right answer. -/
theorem cmDescend_M_tag_eq_naive_iff :
    (cmDescend (b := true) hg hw t).γ = t.val.descended.γ ↔
      (0 ∈ w → (firstHas t.val.P .c ↔ firstHas t.val.Q .d)) := by
  by_cases hz : 0 ∈ w
  · have ha := cmDescend_M_selected hg hw t hz
    have hn := naiveM_tag (τ := t.val) t.property.1
    constructor
    · intro he _
      rw [he] at ha
      exact hn.1.symm.trans ha.1
    · intro h
      by_cases hc : firstHas t.val.P .c
      · exact (ha.1.mpr ((h hz).mp hc)).trans (hn.1.mpr hc).symm
      · exact (ha.2.mpr (mt (h hz).mpr hc)).trans (hn.2.mpr hc).symm
  · simp [cmDescend_of_absent (b := true) hg hw hz t,hz]

end DualPart.Counting
