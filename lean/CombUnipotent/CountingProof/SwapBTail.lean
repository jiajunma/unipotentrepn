import CombUnipotent.CountingProof.SwapB
import CombUnipotent.CountingProof.TailClass

/-! # The whole corrected tail is fixed under all B swaps. -/

namespace DualPart.SwapB

open LayerCuts SignatureCounts

variable {P Q P' Q' : YoungDiagram} {γ : RootType} {w : PPSet}

def word (γ : RootType) (m n t r : ℕ) : List DRCSymbol :=
  (if m ≤ t then (if γ = .Bplus then .c else .s)
   else if m ≤ r then .r else .d) ::
  (List.range (n-m)).map fun i ↦ if m+i < t then .s else if m+i < r then .r else .d

theorem word_eq (hb : γ = .Bplus ∨ γ = .Bminus) (A : Columns P Q)
    (hl : P.colLen 0 ≤ Q.colLen 0) :
    (decode (toTable hb A)).val.selectedTail =
      word γ (max (P.colLen 0) (Q.colLen 1)) (Q.colLen 0) (A.t 0) (A.r 0) := by
  let m := max (P.colLen 0) (Q.colLen 1)
  let D := (toTable hb A).right.draw Q
  have hp (i : ℕ) (hi : i < Q.colLen 0) :
      D.paint i 0 =
      if i < A.z 0 then .dot else if i < A.t 0 then .s else if i < A.r 0 then .r else .d := by
    change ((toTable hb A).right.draw Q).paint i 0 = _
    rw [Cuts.draw_mem hi]
    by_cases h : i < A.r 0 <;> simp [Cuts.symbol,toTable,h]
  have hm : m ≤ Q.colLen 0 := max_le hl (Q.colLen_anti _ _ (by decide))
  have hz : A.z 0 ≤ m := (A.left 0).1.trans (le_max_left _ _)
  have ht := A.bounds 0
  let τ := (decode (toTable hb A)).val
  have he : τ.selectedTail = τ.extraBAt m :: PBP.slice D m := by
    have hg : τ.γ = γ := rfl
    rcases hb with h|h <;> simp only [PBP.selectedTail,hg,h] <;> rfl
  rw [he]
  apply congrArg₂ List.cons
  · change (if m = 0 ∨ D.paint (m-1) 0 = .dot ∨ D.paint (m-1) 0 = .s then
      (if γ = .Bplus then DRCSymbol.c else .s) else D.paint (m-1) 0) =
      if m ≤ A.t 0 then (if γ = .Bplus then .c else .s) else if m ≤ A.r 0 then .r else .d
    by_cases hn : m = 0
    · simp [hn]
    · rw [hp _ (by omega)]
      split_ifs <;> first | rfl | omega | grind
  · change (List.range (Q.colLen 0 - m)).map (fun i ↦ D.paint (m+i) 0) =
      (List.range (Q.colLen 0 - m)).map _
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [hp _ (by omega),ite_eq_right (by omega)]

theorem Rel.cut (h : Rel P Q P' Q' w) :
    max (P'.colLen 0) (Q'.colLen 1) = max (P.colLen 0) (Q.colLen 1) := by
  rw [h.left,h.right 0]
  split
  · exact max_comm _ _
  · rfl

theorem Rel.le (h : Rel P Q P' Q' w) (hl : P.colLen 0 ≤ Q.colLen 0) :
    P'.colLen 0 ≤ Q'.colLen 0 := by
  rw [h.head,h.left]
  split
  · exact Q.colLen_anti _ _ (by decide)
  · exact hl

theorem equiv_tail (hb : γ = .Bplus ∨ γ = .Bminus) (h : Rel P Q P' Q' w)
    (hl : P.colLen 0 ≤ Q.colLen 0) (τ : PBPSet γ P Q) :
    (equiv hb h τ).val.selectedTail = τ.val.selectedTail := by
  change (decode (toTable hb (move h (ofTable hb (encode τ))))).val.selectedTail = _
  rw [word_eq hb _ (h.le hl),h.cut,h.head]
  have he := word_eq hb (ofTable hb (encode τ)) hl
  rw [to_of,decode_encode] at he
  exact he.symm

theorem equiv_class (hb : γ = .Bplus ∨ γ = .Bminus) (h : Rel P Q P' Q' w)
    (hl : P.colLen 0 ≤ Q.colLen 0) (τ : PBPSet γ P Q) :
    tailClass (equiv hb h τ).val = tailClass τ.val := by
  have aux {U V : YoungDiagram} (a : PBPSet γ U V) (ha : U.colLen 0 ≤ V.colLen 0) :
      tailClass a.val = wordClass a.val.selectedTail :=
    class_B (by rw [a.property.1]; exact hb) (by rw [a.property.2.1,a.property.2.2]; exact ha)
  rw [aux _ (h.le hl),aux τ hl,equiv_tail hb h hl]

theorem initial_le (hb : γ = .Bplus ∨ γ = .Bminus) (dp : DualPart) :
    (shapes dp γ ∅).1.colLen 0 ≤ (shapes dp γ ∅).2.colLen 0 := by
  rw [shapes_first_B dp hb]
  have h := shapes_pair dp γ ∅ 0
  have := row_le dp (show 1 ≤ 2 by decide)
  rcases hb with rfl|rfl <;>
    simp [leftSlot,rightSlot,pairHeights,oddRows,RootType.pairStart] at h <;> omega

end DualPart.SwapB

namespace DualPart

open SignatureCounts

variable {dp : DualPart} {γ : RootType} {w : PPSet}

theorem pairShiftB_tail (hb : γ = .Bplus ∨ γ = .Bminus) (τ : Paintings dp γ ∅) :
    (pairShiftB hb dp w τ).val.selectedTail = τ.val.paperTailSymbols := by
  refine (SwapB.equiv_tail hb (SwapB.on_shapes hb dp w) (SwapB.initial_le hb dp) τ).trans ?_
  apply PBP.selectedTail_B (by rw [τ.property.1]; exact hb)
  rw [τ.property.2.1,τ.property.2.2]
  have h := shapes_pair dp γ ∅ 0
  have := row_le dp (show 2 ≤ 3 by decide)
  rcases hb with rfl|rfl <;>
    simp [leftSlot,rightSlot,pairHeights,oddRows,RootType.pairStart] at h <;> omega

theorem pairShiftB_class (hb : γ = .Bplus ∨ γ = .Bminus) (τ : Paintings dp γ ∅) :
    tailClass (pairShiftB hb dp w τ).val = tailClass τ.val :=
  SwapB.equiv_class hb (SwapB.on_shapes hb dp w) (SwapB.initial_le hb dp) τ

end DualPart
