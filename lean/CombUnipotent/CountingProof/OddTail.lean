import CombUnipotent.CountingProof.OddWeight
import CombUnipotent.CountingProof.TailClass
import CombUnipotent.MYD.DException

/-!
# Stability of the D tail under a change of primitive selection

A change at the first pair keeps the symbols from the corrected cut.
A change at the next pair must also keep the bottom of column two,
which is read by the interval test for a balanced first pair.
-/

namespace PBP

theorem same_D_tail {τ σ : PBP} (ht : τ.γ = .D) (hs : σ.γ = .D)
    (hn : τ.P.shape.colLen 0 = σ.P.shape.colLen 0) (hm : τ.cutD = σ.cutD)
    (hc : τ.correctD ↔ σ.correctD)
    (he : ∀ i, τ.cutD ≤ i → i < τ.P.shape.colLen 0 → τ.P.paint i 0 = σ.P.paint i 0) :
    τ.selectedTail = σ.selectedTail := by
  have hx : slice τ.P τ.cutD = slice σ.P σ.cutD := by
    rw [slice,slice,← hn,← hm]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    exact he _ (by omega) (by omega)
  simp only [selectedTail,ht,hs,hx,hn,hc]

end PBP

namespace DualPart.OddSwap

open LayerCuts

variable {P Q P' Q' : YoungDiagram} {k X Y i j : ℕ}

theorem Chain.paintD (τ : PBPSet .D P Q) (h : i < P.colLen j) :
    τ.val.P.paint i j =
      (((Chain.dEquiv P Q τ).val).cuts Q.colLen).symbol i j := by
  have ha : (dEquiv P Q).symm (dEquiv P Q τ) = τ := Equiv.symm_apply_apply _ _
  exact (congrArg (fun t : PBPSet .D P Q ↦ t.val.P.paint i j) ha.symm).trans
    (Cuts.draw_mem h)

namespace Exchange

theorem untouched (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen k X Y)
    (τ : PBPSet .D P Q) (hj : j ≤ k) (hi : i < P.colLen j) (hx : j = k → X ≤ i) :
    (r.equivD τ).val.P.paint i j = τ.val.P.paint i j := by
  have hi' : i < P'.colLen j := by rw [r.left j (by omega)]; exact hi
  have he : Chain.dEquiv P' Q' (r.equivD τ) = r.onD (Chain.dEquiv P Q τ) :=
    Equiv.apply_symm_apply _ _
  rw [Chain.paintD _ hi',Chain.paintD _ hi,he]
  let A := (Chain.dEquiv P Q τ).val
  change ((r.erase A).cuts Q'.colLen).symbol i j = (A.cuts Q.colLen).symbol i j
  by_cases hjk : j = k
  · subst j
    have hh := hx rfl
    have hl := r.lt
    let W := (A.window k).erase X Y (A.edge Q.colLen k)
    have hw : W.SameHead X (A.window k) := Window.same_erase
    simp only [Window.SameHead,Chain.window] at hw
    have ht : i < W.t ↔ i < A.t k := by omega
    have hr : i < W.r ↔ i < A.r k := by omega
    change ((A.patch k W).cuts Q'.colLen).symbol i k = _
    simp only [Cuts.symbol,Chain.cuts,Chain.patch,r.dstQ,r.srcQ,ite_true,
      ite_eq_right (show ¬ i < X by omega),ite_eq_right (show ¬ i < Y by omega),
      ht,hr,hw.2.2]
    rfl
  · simp only [Cuts.symbol,Chain.cuts,erase,Chain.patch,r.right j hjk,
      hjk,show j ≠ k+1 by omega,show j ≠ k+2 by omega,↓reduceIte]
    rfl

theorem cut (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen k X Y) :
    max (Q'.colLen 0) (P'.colLen 1 - 1) = max (Q.colLen 0) (P.colLen 1 - 1) := by
  by_cases hk : k = 0
  · subst k
    rw [r.srcP,r.srcQ,r.dstP,r.dstQ,Nat.add_sub_cancel,Nat.add_sub_cancel,max_comm]
  · rw [r.left 1 (by omega),r.right 0 (by omega)]

theorem correction (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen k X Y)
    (τ : PBPSet .D P Q) : (r.equivD τ).val.correctD ↔ τ.val.correctD := by
  rw [PBP.correctD_interval,PBP.correctD_interval,(r.equivD τ).property.2.1,
    (r.equivD τ).property.2.2,τ.property.2.1,τ.property.2.2]
  by_cases hk : k = 0
  · subst k
    rw [r.srcP,r.srcQ,r.dstP,r.dstQ]
    simp [r.lt.ne,r.lt.ne']
  rw [r.left 1 (by omega),r.left 0 (by omega),r.right 0 (by omega)]
  apply and_congr_right_iff.mpr
  intro he
  have hh : 1 = k → X ≤ Q.colLen 0 := by
    intro hj; subst k; rw [← r.dstQ,← r.right 0 (by decide)]
    exact Q'.colLen_anti _ _ (by decide)
  rw [r.untouched τ (j := 1) (by omega) (by omega) hh]
  apply and_congr_right_iff.mpr
  intro _
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ imp_congr_right fun _ ↦ ?_
  rw [r.untouched τ (j := 0) (Nat.zero_le k) hi (by omega)]

theorem tail (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen k X Y)
    (τ : PBPSet .D P Q) : (r.equivD τ).val.selectedTail = τ.val.selectedTail := by
  have hn := (r.equivD τ).property.2
  have ho := τ.property.2
  apply PBP.same_D_tail (r.equivD τ).property.1 τ.property.1
    (by rw [hn.1,ho.1,r.left 0 (by omega)])
    (by rw [PBP.cutD,PBP.cutD,hn.1,hn.2,ho.1,ho.2,r.cut]) (r.correction τ)
  intro i hi ha
  rw [hn.1,r.left 0 (by omega)] at ha
  apply r.untouched τ (Nat.zero_le k) ha
  intro hk
  subst k
  rw [PBP.cutD,hn.2,r.dstQ] at hi
  omega

end Exchange
end DualPart.OddSwap

namespace DualPart
open SignatureCounts

variable {dp : DualPart} {w : PPSet}

theorem pairShiftD_tail (hg : GoodParity dp .D) (hw : w ∈ selections dp .D)
    (τ : Paintings dp .D w) : (pairShiftD hg hw τ).val.selectedTail = τ.val.selectedTail :=
  reduceSelection_preserves _ PBP.selectedTail
    (fun {_} hs {_} hk t ↦ (OddSwap.exchangeD hg hs hk).tail t) hw τ

theorem pairShiftD_class (hg : GoodParity dp .D) (hw : w ∈ selections dp .D)
    (τ : Paintings dp .D w) : tailClass (pairShiftD hg hw τ).val = tailClass τ.val := by
  rw [class_D (pairShiftD hg hw τ).property.1,class_D τ.property.1,pairShiftD_tail]

end DualPart
