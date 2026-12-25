import CombUnipotent.CountingProof.BDDescent

/-! # Reading the naive B descent in column coordinates -/

namespace LayerCuts.Cuts

theorem read_dotS (D : PaintedYoungDiagram) (hm : D.layerMonotone) (j : ℕ) :
    PBP.dotScolLen D j = (read D hm).t j :=
  PBP.dotScolLen_eq_dotSdiag_colLen D hm j

end LayerCuts.Cuts

namespace DualPart.SwapB
open LayerCuts

variable {P Q P' Q' : YoungDiagram} {γ : RootType} {w : PPSet} {i j m : ℕ}

theorem coords_move (hb : PBP.IsB γ) (h : Rel P Q P' Q' w) (t : PBPSet γ P Q) :
    coords hb P' Q' (equiv hb h t) = move h (coords hb P Q t) :=
  (coords hb P' Q').apply_symm_apply _

theorem read_left (hb : PBP.IsB γ) (t : PBPSet γ P Q) (hi : i < P.colLen j) :
    t.val.descentPaintL_BM i j =
      if i < (coords hb P Q t).t (j+1) then .dot
      else if i < (coords hb P Q t).z j then .s else .c := by
  obtain ⟨_,ht,hr,hc,_⟩ := format hb (encode t)
  rw [PBP.descentPaintL_BM,Cuts.read_dotS _ t.val.mono_Q,Cuts.read_dotS _ t.val.mono_P]
  change (if i < (encode t).right.t (j+1) then _ else
    if i < (encode t).left.t j then _ else _) =
    if i < (encode t).right.t (j+1) then _ else if i < (encode t).right.z j then _ else _
  rw [ht]
  split_ifs with _ h
  · rfl
  · rfl
  · apply (Cuts.read_c (hm := t.val.mono_P)).mpr
    change (encode t).left.r j ≤ i ∧ i < (encode t).left.c j
    rw [hr,hc]
    exact ⟨le_of_not_gt h,hi⟩

theorem read_right (hb : PBP.IsB γ) (t : PBPSet γ P Q) (hi : i < Q.colLen (j+1)) :
    t.val.descentPaintR_BM i j =
      if i < (coords hb P Q t).t (j+1) then .dot
      else if i < (coords hb P Q t).r (j+1) then .r else .d := by
  have hc := (format hb (encode t)).2.2.2.2
  rw [PBP.descentPaintR_BM,Cuts.read_dotS _ t.val.mono_Q]
  change (if i < (encode t).right.t (j+1) then _ else _) =
    if i < (encode t).right.t (j+1) then _ else if i < (encode t).right.r (j+1) then _ else _
  split_ifs with ht hr
  · rfl
  · exact (Cuts.read_r (hm := t.val.mono_Q)).mpr ⟨le_of_not_gt ht,hr⟩
  · apply (Cuts.read_d (hm := t.val.mono_Q)).mpr
    change (encode t).right.c (j+1) ≤ i ∧ i < t.val.Q.shape.colLen (j+1)
    rw [hc,t.property.2.2]
    exact ⟨le_of_not_gt hr,hi⟩

theorem read_test (hb : PBP.IsB γ) (t : PBPSet γ P Q) (hm : m ≤ Q.colLen 0) :
    (0 < m ∧ (t.val.Q.paint (m-1) 0 = .r ∨ t.val.Q.paint (m-1) 0 = .d)) ↔
      (coords hb P Q t).t 0 < m := by
  let A := coords hb P Q t
  have hc := (format hb (encode t)).2.2.2.2
  rw [Cuts.read_r (hm := t.val.mono_Q),Cuts.read_d (hm := t.val.mono_Q)]
  change (0 < m ∧ (A.t 0 ≤ m-1 ∧ m-1 < A.r 0 ∨
    (encode t).right.c 0 ≤ m-1 ∧ m-1 < t.val.Q.shape.colLen 0)) ↔ A.t 0 < m
  rw [hc,t.property.2.2]
  change (0 < m ∧ (A.t 0 ≤ m-1 ∧ m-1 < A.r 0 ∨ A.r 0 ≤ m-1 ∧ m-1 < Q.colLen 0)) ↔ _
  have := A.zero
  omega

theorem correctB_iff (hb : PBP.IsB γ) (t : PBPSet γ P Q) (hl : P.colLen 0 ≤ Q.colLen 0) :
    t.val.correctB ↔ (coords hb P Q t).t 0 < P.colLen 0 := by
  rw [PBP.correctB,t.property.2.1]
  exact read_test hb t hl

/-- With the pair selected, the boundary on the short column never triggers
the left correction. The check at the long column forces a final d. -/
theorem short (hb : PBP.IsB γ) (t : PBPSet γ P Q) (hl : P.colLen 0 < Q.colLen 1) :
    ¬t.val.correctB ∧
      ((t.val.Q.paint (Q.colLen 1-1) 0 = .r ∨ t.val.Q.paint (Q.colLen 1-1) 0 = .d) →
        t.val.descentPaintR_BM (Q.colLen 1-1) 0 = .d) := by
  have hm := Q.colLen_anti 0 1 (by decide)
  have hp : 0 < Q.colLen 1 := by omega
  have h := (coords hb P Q t).mid 0
  simp only [Nat.zero_add] at h
  have h' := (coords hb P Q t).right 1
  rw [correctB_iff hb t (hl.le.trans hm)]
  refine ⟨by omega,?_⟩
  intro hc
  have ht := (read_test hb t hm).mp ⟨hp,hc⟩
  rw [read_right hb t (j := 0) (by simp only [Nat.zero_add]; omega)]
  simp only [Nat.zero_add]
  split_ifs <;> first | rfl | omega

end DualPart.SwapB
