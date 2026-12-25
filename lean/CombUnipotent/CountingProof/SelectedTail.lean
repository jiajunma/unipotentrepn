import CombUnipotent.CountingProof.SignatureCounts

/-!
# The cut in Counting §10.5 for an arbitrary primitive selection

The heights at the two slots of a primitive pair may be exchanged. The
start of the tail is determined by the second *row*, independently of
that exchange. Counting includes a formal d for the empty D diagram.
-/

namespace PBP

def cutB (τ : PBP) := max (τ.P.shape.colLen 0) (τ.Q.shape.colLen 1)
def cutD (τ : PBP) := max (τ.Q.shape.colLen 0) (τ.P.shape.colLen 1 - 1)

def extraBAt (τ : PBP) (m : ℕ) : DRCSymbol :=
  let x := τ.Q.paint (m - 1) 0
  if m = 0 ∨ x = .dot ∨ x = .s then
    if τ.γ = .Bplus then .c else .s
  else x

def slice (D : PaintedYoungDiagram) (m : ℕ) :=
  (List.range (D.shape.colLen 0 - m)).map fun i ↦ D.paint (m+i) 0

/-- Multiset of (10.7), before sorting in layer order. -/
def selectedTail (τ : PBP) : List DRCSymbol :=
  match τ.γ with
  | .Bplus | .Bminus => τ.extraBAt τ.cutB :: slice τ.Q τ.cutB
  | .D =>
    if τ.P.shape.colLen 0 = 0 then [.d] else
    let xs := slice τ.P τ.cutD
    if τ.correctD then .c :: xs.tail else xs
  | .C | .M => []

theorem selectedTail_B {τ : PBP} (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus)
    (h : τ.Q.shape.colLen 1 ≤ τ.P.shape.colLen 0) :
    τ.selectedTail = τ.paperTailSymbols := by
  rcases hg with hγ|hγ <;>
    simp only [selectedTail,paperTailSymbols,hγ,cutB,max_eq_left h] <;> rfl

theorem selectedTail_D {τ : PBP} (hg : τ.γ = .D) (hp : τ.P.shape.colLen 0 ≠ 0)
    (h : τ.P.shape.colLen 1 ≤ τ.Q.shape.colLen 0 + 1) :
    τ.selectedTail = τ.paperTailSymbols := by
  simp only [selectedTail,paperTailSymbols,hg,ite_eq_right hp,cutD,
    max_eq_left (show τ.P.shape.colLen 1 - 1 ≤ τ.Q.shape.colLen 0 by omega)]
  rfl

end PBP

namespace DualPart

def tailSizeBD (dp : DualPart) := (row dp 1 - row dp 2) / 2 + 1

namespace CutExample

private def b : PBP := PBP.ofLegal .Bplus
  (.onShape (shapes [2,2] .Bplus {0}).1 fun _ _ ↦ .dot)
  (.onShape (shapes [2,2] .Bplus {0}).2 fun _ j ↦ if j = 0 then .s else .r)
  (by simp only [shapes,regular,List.mergeSort_eq_insertionSort]; decide +kernel)

private def d : PBP := PBP.ofLegal .D
  (.onShape (shapes [3,3,1,1] .D {0}).1 fun _ j ↦ if j = 0 then .s else .r)
  (.onShape (shapes [3,3,1,1] .D {0}).2 fun _ _ ↦ .dot)
  (by simp only [shapes,regular,List.mergeSort_eq_insertionSort]; decide +kernel)

theorem selected_B :
    GoodParity [2,2] .Bplus ∧ {0} ∈ selections [2,2] .Bplus ∧
    ∃ τ : Paintings [2,2] .Bplus {0}, tailSizeBD [2,2] = 1 ∧
      τ.val.paperTailSymbols = [.c,.s] ∧ τ.val.selectedTail = [.c] := by
  refine ⟨by simp [GoodParity,oddRows],by simp only [selections,primitivePairs,row,regular,List.mergeSort_eq_insertionSort]; decide +kernel,⟨b,rfl,rfl,rfl⟩,?_,?_⟩
  · simp only [tailSizeBD,row,regular,List.mergeSort_eq_insertionSort]; decide +kernel
  · change b.paperTailSymbols = _ ∧ b.selectedTail = _
    simp only [PBP.paperTailSymbols,PBP.tailExtraB,PBP.excessB,PBP.tailLen_B,
      PBP.selectedTail,PBP.cutB,PBP.extraBAt,PBP.slice,YoungDiagram.colLen_eq_card,
      show b.γ = .Bplus by rfl]
    simp only [b,shapes,regular,List.mergeSort_eq_insertionSort]; decide +kernel

theorem selected_D :
    GoodParity [3,3,1,1] .D ∧ {0} ∈ selections [3,3,1,1] .D ∧
    ∃ τ : Paintings [3,3,1,1] .D {0}, tailSizeBD [3,3,1,1] = 1 ∧
      τ.val.paperTailSymbols = [.s,.s] ∧ τ.val.selectedTail = [.s] := by
  refine ⟨by simp [GoodParity,oddRows],by simp only [selections,primitivePairs,row,regular,List.mergeSort_eq_insertionSort]; decide +kernel,⟨d,rfl,rfl,rfl⟩,?_,?_⟩
  · simp only [tailSizeBD,row,regular,List.mergeSort_eq_insertionSort]; decide +kernel
  · change d.paperTailSymbols = _ ∧ d.selectedTail = _
    simp only [PBP.paperTailSymbols,PBP.excessD,PBP.tailLen_D,
      PBP.selectedTail,PBP.cutD,PBP.slice,show d.γ = .D by rfl,
      ite_eq_right (show ¬d.correctD by
        apply fun hn ↦ (show d.P.shape.colLen 1 ≠ d.Q.shape.colLen 0 + 1 from ?_) hn.1
        simp only [YoungDiagram.colLen_eq_card,d,shapes,regular,List.mergeSort_eq_insertionSort]; decide +kernel),YoungDiagram.colLen_eq_card]
    simp only [d,shapes,regular,List.mergeSort_eq_insertionSort]; decide +kernel

end CutExample
end DualPart

namespace DualPart

variable {dp : DualPart} {γ : RootType} {wp : PPSet}

theorem GoodParity.mod_row (hg : GoodParity dp γ) {i : ℕ} (hi : 0 < row dp i) :
    row dp i % 2 = (oddRows γ).toNat := by
  apply hg _ _ hi
  have hm : row dp i ∈ regular dp := by
    unfold row List.getD at hi ⊢
    cases h : (regular dp)[i - 1]? with
    | none => simp [h] at hi
    | some r => exact List.mem_of_getElem? h
  exact (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp hm)).1

theorem cutB_eq (hb : γ = .Bplus ∨ γ = .Bminus) (τ : Paintings dp γ wp) :
    τ.val.cutB = row dp 2 / 2 := by
  rw [PBP.cutB,τ.property.2.1, τ.property.2.2]
  have h := shapes_pair dp γ wp 0
  have hl := row_le dp (show 2 ≤ 3 by decide)
  rcases hb with rfl|rfl <;>
    simp [pairHeights,oddRows,RootType.pairStart,leftSlot,rightSlot] at h <;>
    split at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem cutD_eq (τ : Paintings dp .D wp) :
    τ.val.cutD = (row dp 2 - 1) / 2 := by
  rw [PBP.cutD,τ.property.2.1,τ.property.2.2]
  have h := shapes_pair dp .D wp 0
  have hl := row_le dp (show 2 ≤ 3 by decide)
  simp [pairHeights,oddRows,RootType.pairStart,leftSlot,rightSlot] at h
  split at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem selectedTail_length_B (hg : GoodParity dp γ) (hb : γ = .Bplus ∨ γ = .Bminus)
    (τ : Paintings dp γ wp) : τ.val.selectedTail.length = tailSizeBD dp := by
  have h₂ : row dp 2 % 2 = 0 := by
    by_cases ht : 0 < row dp 2
    · rw [hg.mod_row ht]; rcases hb with rfl|rfl <;> rfl
    · omega
  have he := cutB_eq hb τ
  have hc := shapes_first_B dp hb wp
  have hl := row_le dp (show 1 ≤ 2 by decide)
  rcases hb with rfl | rfl <;>
    simp only [PBP.selectedTail,τ.property.1,PBP.slice,List.length_cons,List.length_map,
      List.length_range,he,τ.property.2.2,hc,tailSizeBD] <;> omega

theorem selectedTail_length_D (hg : GoodParity dp .D) (τ : Paintings dp .D wp) :
    τ.val.selectedTail.length = tailSizeBD dp := by
  have h₂ : row dp 2 = 0 ∨ row dp 2 % 2 = 1 := by
    by_cases ht : 0 < row dp 2
    · exact Or.inr (hg.mod_row ht)
    · omega
  have h₁ : row dp 1 = 0 ∨ row dp 1 % 2 = 1 := by
    by_cases ht : 0 < row dp 1
    · exact Or.inr (hg.mod_row ht)
    · omega
  have hl := row_le dp (show 1 ≤ 2 by decide)
  have he : (PBP.slice τ.val.P τ.val.cutD).length =
      (row dp 1 + 1)/2 - (row dp 2 - 1)/2 := by
    simp only [PBP.slice,List.length_map,List.length_range,cutD_eq,τ.property.2.1,shapes_first_D]
  have hf : τ.val.P.shape.colLen 0 = (row dp 1 + 1)/2 := by rw [τ.property.2.1,shapes_first_D]
  simp only [PBP.selectedTail,τ.property.1,tailSizeBD]
  split_ifs <;> simp only [List.length_cons,List.length_nil,List.length_tail,he] <;> omega

end DualPart
