import CombUnipotent.CountingProof.OddGrid
import CombUnipotent.CountingProof.BCells

/-! # Descent of the D height array -/

namespace DualPart.OddSwap
open ShapeShiftC

variable {P Q P' Q' : YoungDiagram} {i j : ℕ}

theorem cell_layer (t r c n i : ℕ) (hi : i < n) :
    (leftColor (cell t r c n i)).layerOrd - 1 = cell t r c n i := by
  unfold cell
  split_ifs <;> rfl

namespace Chain

theorem t_D (s : PBPSet .D P Q) (j : ℕ) :
    PBP.dotScolLen s.val.P j = (dEquiv P Q s).val.t j :=
  LayerCuts.Cuts.read_dotS s.val.P s.val.mono_P j

theorem crop_left (s : PBPSet .D P Q) (hi : i < P.colLen (j+1)) :
    s.val.descentPaintL_DC i j = leftColor ((dEquiv P Q s).val.crop P.colLen i j) := by
  have hv := Valid.col (dEquiv P Q s).property (j+1)
  rw [PBP.descentPaintL_DC,t_D,paintD s hi]
  simp only [LayerCuts.Cuts.symbol,cuts,crop,cell,hi,↓reduceIte]
  by_cases ht : i < (dEquiv P Q s).val.t (j+1)
  · simp [ht,ShapeShiftC.leftColor]
  · have hq : ¬i < Q.colLen (j+1) := by omega
    simp only [ht,hq,↓reduceIte]
    by_cases hr : i < (dEquiv P Q s).val.r (j+1) <;>
      by_cases hc : i < (dEquiv P Q s).val.c (j+1) <;> simp [hr,hc,leftColor]

theorem crop_outside (s : PBPSet .D P Q) (hi : P.colLen (j+1) ≤ i) :
    (dEquiv P Q s).val.crop P.colLen i j = 4 := by
  have hv := Valid.col (dEquiv P Q s).property (j+1)
  unfold crop cell
  split_ifs <;> omega

theorem crop_encode (s : PBPSet .D P Q) (t : PBPSet .C P' Q')
    (hs : t.val = s.val.descended) (hn : P.colLen 1 ≤ Q.colLen 0) :
    encode t = (dEquiv P Q s).val.crop P.colLen := by
  have hd := s.val.isDescent_descended
  have he : P' = P.shiftLeft := by
    rw [← t.property.2.1,hs,hd.shapeP]
    simp [PBP.nextShapeP,s.property.1,PBP.descentSide,s.property.2.1]
  have hf : ¬s.val.correctD := by
    intro h
    have h' : s.val.P.shape.colLen 1 = s.val.Q.shape.colLen 0 + 1 := h.1
    rw [s.property.2.1,s.property.2.2] at h'
    omega
  funext i j
  rw [encode,show P'.colLen j = P.colLen (j+1) by rw [he,YoungDiagram.colLen_shiftLeft]]
  split
  · next hi =>
    have hm : (i,j) ∈ s.val.descended.P.shape := by
      rw [← hs,t.property.2.1,he,YoungDiagram.mem_shiftLeft]
      exact YoungDiagram.mem_iff_lt_colLen.mpr hi
    rw [hs,hd.paintP i j hm,PBP.nextPaintP,s.property.1]
    simp only [hf,false_and,↓reduceIte]
    rw [crop_left s hi]
    exact cell_layer _ _ _ _ _ hi
  · next hi => exact (crop_outside s (le_of_not_gt hi)).symm

end Chain

namespace Exchange

variable {X Y : ℕ} {U V : YoungDiagram}

/-- The grid to which Lemma 10.3 is applied after the ordinary descent. -/
theorem encode_after_erase (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen 0 X Y)
    (t : PBPSet .D P Q) (u : PBPSet .C U V) (hs : u.val = (r.equivD t).val.descended) :
    encode u = (r.erase (Chain.dEquiv P Q t).val).crop P'.colLen := by
  have he : Chain.dEquiv P' Q' (r.equivD t) = r.onD (Chain.dEquiv P Q t) :=
    (Chain.dEquiv P' Q').apply_symm_apply _
  have hl : P'.colLen 1 ≤ Q'.colLen 0 := by
    rw [r.dstP,r.dstQ]
    exact r.lt
  rw [Chain.crop_encode _ _ hs hl,he]
  rfl

end Exchange
end DualPart.OddSwap
