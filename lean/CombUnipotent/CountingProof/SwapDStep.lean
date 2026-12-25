import CombUnipotent.CountingProof.DWindow

/-! # D descent followed by the C change of shape -/

namespace DualPart.OddSwap
open ShapeShiftC

variable {X Y i j : ℕ}

theorem Inner.t_lower {A : Inner} {E : Edge} (h : A.Fits E Y X) (hi : i < Y) :
    i < (A.lower X Y E).t ↔ i < A.t := by
  unfold Inner.Fits at h
  unfold Inner.lower
  split_ifs <;> simp only <;> omega

theorem Window.t_erase {W : Window} {E : Edge} {n : ℕ} (hlt : Y < X)
    (h : W.Fits E n Y X) (hi : i < Y) :
    i < (W.erase X Y E).inner.t ↔ i < W.inner.t := by
  simp only [Window.erase,Inner.t_lower (Window.correct_free hlt h).2 hi]
  unfold Window.correct
  split_ifs <;> rfl

namespace Exchange
open Chain

variable {P Q P' Q' U V U' V' : YoungDiagram}

theorem dot_erase (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen 0 X Y)
    (t : PBPSet .D P Q) (hi : i < Q.colLen j) :
    i < PBP.dotScolLen (r.equivD t).val.P (j+1) ↔ i < PBP.dotScolLen t.val.P (j+1) := by
  have he : dEquiv P' Q' (r.equivD t) = r.onD (dEquiv P Q t) :=
    (dEquiv P' Q').apply_symm_apply _
  rw [t_D,t_D,he]
  let A := (dEquiv P Q t).val
  change i < (r.erase A).t (j+1) ↔ i < A.t (j+1)
  cases j with
  | zero =>
    rw [r.srcQ] at hi
    change i < ((r.erase A).window 0).inner.t ↔ i < (A.window 0).inner.t
    rw [erase,Chain.window_patch,Window.t_erase r.lt
      (fits_window (dEquiv P Q t).property r.srcP r.srcQ) hi]
  | succ j => simp [erase,Chain.patch]

theorem right_naive (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen 0 X Y)
    (t : PBPSet .D P Q) (hi : i < Q.colLen j) :
    (r.equivD t).val.descended.Q.paint i j = t.val.fullDescentPaintR_DC i j := by
  have hu := (r.equivD t).val.isDescent_descended
  have hg := (r.equivD t).property
  have hk : i < Q'.colLen j := by
    by_cases hj : j = 0
    · subst j
      rw [r.srcQ] at hi
      rw [r.dstQ]
      exact hi.trans r.lt
    rwa [r.right j hj]
  have hm : (i,j) ∈ (r.equivD t).val.descended.Q.shape := by
    simpa [YoungDiagram.mem_iff_lt_colLen,hu.shapeQ,PBP.nextShapeQ,hg.1,hg.2.2,
      PBP.descentSide] using hk
  rw [hu.paintQ i j hm,PBP.nextPaintQ,hg.1]
  simp only [PBP.fullDescentPaintR_DC,PBP.descentPaintR_DC,hg.2.2,t.property.2.2,
    r.dot_erase t hi,hk,hi,↓reduceIte]

/-- Input u is the ordinary C descent of the erased D painting. -/
theorem selected_left (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen 0 X Y)
    (t : PBPSet .D P Q) (u : PBPSet .C U V) (hs : u.val = (r.equivD t).val.descended)
    (g : ShapeShiftC.Rel U V U' V') (hv : V.colLen 0 = X) (hv' : V'.colLen 0 = Y)
    (hi : i < P.colLen (j+1)) :
    (shapeShiftCEquiv g u).val.P.paint i j = t.val.fullDescentPaintL_DC i j := by
  have h := (dEquiv P Q t).property
  rw [shapeShiftCEquiv_P,hv,hv',r.encode_after_erase t u hs]
  cases j with
  | zero => rw [r.up_zero h,r.rule_zero t hi]
  | succ j =>
    rw [r.up_succ h,PBP.fullDescentPaintL_DC_eq_naive (by omega),crop_left t hi]

theorem selected_right (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen 0 X Y)
    (t : PBPSet .D P Q) (u : PBPSet .C U V) (hs : u.val = (r.equivD t).val.descended)
    (g : ShapeShiftC.Rel U V U' V') (hv' : V' = Q) (hi : i < Q.colLen j) :
    (shapeShiftCEquiv g u).val.Q.paint i j = t.val.fullDescentPaintR_DC i j := by
  have hk : i < V'.colLen j := by rwa [hv']
  rw [shapeShiftCEquiv_Q,ite_eq_left hk,hs,r.right_naive t hi]

end Exchange
end DualPart.OddSwap
