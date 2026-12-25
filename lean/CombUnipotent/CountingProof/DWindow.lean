import CombUnipotent.CountingProof.DGrid

/-! # The two bottom cells in the selected D rule -/

namespace DualPart.OddSwap
open ShapeShiftC

namespace Window
variable {W : Window} {E : Edge} {X Y n i : ℕ}

def mark (W : Window) (X : ℕ) : DRCSymbol :=
  if W.t < X then (if W.r < X then .c else .r) else .s

theorem mark_test (W : Window) (X : ℕ) :
    (W.mark X = .r ∨ W.mark X = .c) ↔ W.t < X := by
  unfold mark
  split_ifs <;> simp_all

/-- At a short head the next left column must end in cd. -/
theorem short_end (h : W.Fits E n Y X) (hs : W.t < X) :
    W.inner.r = X-1 ∧ W.inner.c = X ∧ W.inner.t < X := by
  simp only [Fits,Inner.Fits] at h
  omega

theorem correct_cell (h : W.Fits E n Y X) (hi : i < X+1) :
    leftColor ((W.correct X).inner.first X i) =
      if W.mark X = .r ∨ W.mark X = .c then
        if i = X-1 then .r else if i = X then W.mark X else leftColor (W.inner.first X i)
      else leftColor (W.inner.first X i) := by
  simp only [mark_test]
  by_cases hs : W.t < X
  · obtain ⟨hr,hc,ht⟩ := short_end h hs
    rw [ite_eq_left hs]
    by_cases ha : i = X-1
    · have ht' : ¬i < W.inner.t := by omega
      rw [ite_eq_left ha]
      by_cases hk : W.r < X <;>
        simp [correct,hs,hk,Inner.first,cell,ht',show i < X by omega,hi,leftColor]
    rw [ite_eq_right ha]
    by_cases hb : i = X
    · have ht' : ¬i < W.inner.t := by omega
      rw [ite_eq_left hb]
      subst i
      by_cases hk : W.r < X <;>
        simp [correct,mark,hs,hk,Inner.first,cell,ht',leftColor]
    have hu : i < W.inner.r := by omega
    have hv : i < X := by omega
    by_cases hk : W.r < X <;>
      simp [correct,hs,hk,hb,Inner.first,cell,hu,hv,hi]
  · simp [correct,hs]

end Window

namespace Exchange
open Chain

variable {P Q P' Q' : YoungDiagram} {X Y i j : ℕ}

theorem has23 (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen 0 X Y)
    (t : PBPSet .D P Q) : t.val.has23_D := by
  rw [PBP.has23_D,t.property.2.1,t.property.2.2,r.srcP,r.srcQ]
  have := r.lt
  omega

theorem marked (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen 0 X Y)
    (t : PBPSet .D P Q) :
    t.val.P.paint (X-1) 0 = ((dEquiv P Q t).val.window 0).mark X := by
  let A := (dEquiv P Q t).val
  have hh := Chain.fits_window (dEquiv P Q t).property r.srcP r.srcQ
  have hx := r.lt
  have hy := r.srcQ
  have hf : X ≤ A.c 0 ∧ A.c 0 ≤ P.colLen 0 := by
    change (A.window 0).Fits _ _ _ _ at hh
    simp only [Window.Fits,Window.Head,Inner.Fits,window] at hh
    omega
  rw [Chain.paintD t (by omega)]
  change (A.cuts Q.colLen).symbol (X-1) 0 = (A.window 0).mark X
  simp only [cuts,LayerCuts.Cuts.symbol,window,Window.mark]
  have hq : ¬ X - 1 < Q.colLen 0 := by omega
  have hc : X - 1 < A.c 0 := by omega
  simp only [hq,hc,↓reduceIte]
  have ht : X-1 < A.t 0 ↔ ¬ A.t 0 < X := by omega
  have hr : X-1 < A.r 0 ↔ ¬ A.r 0 < X := by omega
  by_cases ha : A.t 0 < X <;> by_cases hb : A.r 0 < X <;> simp [ht,hr,ha,hb]

theorem rule_zero (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen 0 X Y)
    (t : PBPSet .D P Q) (hi : i < P.colLen 1) :
    t.val.fullDescentPaintL_DC i 0 =
      leftColor (((dEquiv P Q t).val.window 0).correct X |>.inner.first X i) := by
  have ha := fits_window (dEquiv P Q t).property r.srcP r.srcQ
  have hk : i < X+1 := by rwa [← r.srcP]
  have hs : PBP.dotScolLen t.val.P 1 + (t.val.P.shape.colLen 1 -
      PBP.dotScolLen t.val.P 1) = X+1 := by
    rw [Nat.add_sub_of_le (PBP.dotScolLen_le_colLen t.val.P t.val.mono_P 1),
      t.property.2.1,r.srcP]
  have he : t.val.P.shape.colLen 1 = X+1 := by rw [t.property.2.1,r.srcP]
  rw [he] at hs
  have hm : X+1-2 = X-1 := by omega
  have hh : 2 ≤ X+1 := by have := r.lt; omega
  rw [Window.correct_cell ha hk]
  simp only [PBP.fullDescentPaintL_DC,r.has23 t,not_true_eq_false,false_and,true_and,
    ne_eq,↓reduceIte,hs,he,hm,hh,Nat.add_sub_cancel,r.marked t]
  rw [Chain.crop_left t hi,Chain.crop_one r.srcP]

end Exchange
end DualPart.OddSwap
