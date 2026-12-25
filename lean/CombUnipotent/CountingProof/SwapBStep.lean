import CombUnipotent.CountingProof.BRule

/-! # The first B exchange and descent commute with the M column swap -/

namespace DualPart.SwapB

variable {P Q P' Q' : YoungDiagram} {γ : RootType} {w : PPSet} {i j : ℕ}

/-- Comparison at the left of the target M painting. -/
theorem step_left (hb : PBP.IsB γ) (h : Rel P Q P' Q' {0}) (hz : 0 ∈ w)
    (t : PBPSet γ P Q) (hi : i < P.colLen j) :
    t.val.countingLB w i j =
      if j = 0 then ((equiv hb h t).val.nextPaintQ i j).translateM
      else (equiv hb h t).val.nextPaintP i j := by
  let u := equiv hb h t
  have hu : u.val.γ = γ := u.property.1
  simp only [PBP.countingLB,hz,not_true_eq_false,false_and,and_false,↓reduceIte]
  rw [read_left hb t hi]
  by_cases hj : j = 0
  · subst j
    have hk : i < Q'.colLen (0+1) := by simpa [h.right] using hi
    rw [ite_eq_left rfl]
    have hq : u.val.nextPaintQ i 0 = u.val.descentPaintR_BM i 0 := by
      rcases hb with rfl|rfl <;> simp [PBP.nextPaintQ,hu]
    rw [hq,read_right hb u hk,show coords hb P' Q' u = _ from coords_move hb h t]
    simp only [move,Finset.mem_singleton,↓reduceIte]
    split_ifs <;> rfl
  · have hk : i < P'.colLen j := by simpa [h.left,hj] using hi
    have hp : u.val.nextPaintP i j = u.val.descentPaintL_BM i j := by
      rcases hb with rfl|rfl <;> simp [PBP.nextPaintP,hu,hj]
    rw [ite_eq_right hj,hp,read_left hb u hk,show coords hb P' Q' u = _ from coords_move hb h t]
    simp [move,hj]

theorem right_iff (hb : PBP.IsB γ) (h : Rel P Q P' Q' {0}) (hl : P.colLen 0 < Q.colLen 1)
    (t : PBPSet γ P Q) :
    (equiv hb h t).val.correctB ↔ t.val.rightTest := by
  have hm := Q.colLen_anti 0 1 (by decide)
  have he : P'.colLen 0 = Q.colLen 1 := by simpa using h.left 0
  have hs : P'.colLen 0 ≤ Q'.colLen 0 := by rw [he,h.head]; exact hm
  have hp : 0 < Q.colLen 1 := by omega
  rw [correctB_iff hb _ hs,he,coords_move,← show
    (0 < Q.colLen 1 ∧ (t.val.Q.paint (Q.colLen 1 - 1) 0 = .r ∨
      t.val.Q.paint (Q.colLen 1 - 1) 0 = .d)) ↔ (move h (coords hb P Q t)).t 0 < Q.colLen 1
    from read_test hb t hm]
  simp [PBP.rightTest,t.property.2.2,hp]

/-- Comparison at the right, including the new last r in (b). -/
theorem step_right (hb : PBP.IsB γ) (h : Rel P Q P' Q' {0}) (hz : 0 ∈ w)
    (hl : P.colLen 0 < Q.colLen 1) (t : PBPSet γ P Q) (hi : i < Q.colLen (j+1)) :
    t.val.countingRB w i j =
      if j = 0 then ((equiv hb h t).val.nextPaintP i j).translateM
      else (equiv hb h t).val.nextPaintQ i j := by
  let u := equiv hb h t
  have hu : u.val.γ = γ := u.property.1
  rw [PBP.countingRB,read_right hb t hi,t.property.1,t.property.2.2]
  by_cases hj : j = 0
  · subst j
    have he : P'.colLen 0 = Q.colLen 1 := by simpa using h.left 0
    have hk : i < P'.colLen 0 := he.symm ▸ hi
    have hp : u.val.nextPaintP i 0 =
        if γ = .Bplus ∧ t.val.rightTest ∧ i = Q.colLen 1 - 1 then .s
        else u.val.descentPaintL_BM i 0 := by
      have ha : u.val.correctB ↔ t.val.rightTest := right_iff hb h hl t
      rcases hb with rfl|rfl <;> simp [PBP.nextPaintP,hu,u.property.2.1,ha,he]
    rw [ite_eq_left rfl,hp,read_left hb u hk,show coords hb P' Q' u = _ from coords_move hb h t]
    simp only [move,Finset.mem_singleton,↓reduceIte,hz,true_and,and_true]
    split_ifs <;> rfl
  · have hk : i < Q'.colLen (j+1) := by simpa [h.right,hj] using hi
    have hq : u.val.nextPaintQ i j = u.val.descentPaintR_BM i j := by
      rcases hb with rfl|rfl <;> simp [PBP.nextPaintQ,hu]
    rw [ite_eq_right hj,hq,read_right hb u hk,show coords hb P' Q' u = _ from coords_move hb h t]
    simp [move,hj]


theorem output (hb : PBP.IsB γ) (t : PBPSet γ P Q) :
    t.val.descended.P.shape = P ∧ t.val.descended.Q.shape = Q.shiftLeft := by
  have h := t.val.isDescent_descended
  rcases hb with rfl|rfl <;>
    simp [h.shapeP,h.shapeQ,PBP.nextShapeP,PBP.nextShapeQ,PBP.descentSide,
      t.property.1,t.property.2.1,t.property.2.2]

theorem left_cell (hb : PBP.IsB γ) (h : Rel P Q P' Q' {0}) (hz : 0 ∈ w)
    (t : PBPSet γ P Q) (hi : i < P.colLen j) :
    t.val.countingLB w i j =
      if j = 0 then ((equiv hb h t).val.descended.Q.paint i j).translateM
      else (equiv hb h t).val.descended.P.paint i j := by
  rw [step_left hb h hz t hi]
  have hu := (equiv hb h t).val.isDescent_descended
  obtain ⟨hp,hq⟩ := output hb (equiv hb h t)
  split
  · rename_i hj
    rw [hu.paintQ]
    rwa [hq,YoungDiagram.mem_shiftLeft,YoungDiagram.mem_iff_lt_colLen,h.right,
      ite_eq_left (Finset.mem_singleton.mpr hj)]
  · rename_i hj
    rw [hu.paintP]
    simpa [hp,YoungDiagram.mem_iff_lt_colLen,h.left,hj] using hi

theorem right_cell (hb : PBP.IsB γ) (h : Rel P Q P' Q' {0}) (hz : 0 ∈ w)
    (hl : P.colLen 0 < Q.colLen 1) (t : PBPSet γ P Q) (hi : i < Q.colLen (j+1)) :
    t.val.countingRB w i j =
      if j = 0 then ((equiv hb h t).val.descended.P.paint i j).translateM
      else (equiv hb h t).val.descended.Q.paint i j := by
  rw [step_right hb h hz hl t hi]
  have hu := (equiv hb h t).val.isDescent_descended
  obtain ⟨hp,hq⟩ := output hb (equiv hb h t)
  split
  · rename_i hj
    rw [hu.paintP]
    rwa [hp,YoungDiagram.mem_iff_lt_colLen,h.left,ite_eq_left (Finset.mem_singleton.mpr hj)]
  · rename_i hj
    rw [hu.paintQ]
    simpa [hq,YoungDiagram.colLen_shiftLeft,YoungDiagram.mem_iff_lt_colLen,h.right,hj] using hi

end DualPart.SwapB
