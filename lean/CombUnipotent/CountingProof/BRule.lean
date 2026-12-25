import CombUnipotent.CountingProof.SwapBCells

/-! # The two B corrections in Counting §10.4

The predicate has23_B from the standalone fallback misses the gap of
one box. Its last d-to-r clause exactly compensates for this gap.
-/

namespace PBP

def rightTest (τ : PBP) : Prop :=
  let i := τ.Q.shape.colLen 1 - 1
  τ.Q.paint i 0 = .r ∨ τ.Q.paint i 0 = .d

instance (τ : PBP) : Decidable τ.rightTest := by unfold rightTest; exact inferInstance

/-- Formula (a) is tested only for the absent pair. -/
def countingLB (τ : PBP) (w : PPSet) (i j : ℕ) : DRCSymbol :=
  if τ.γ = .Bplus ∧ 0 ∉ w ∧ τ.correctB ∧ i = τ.P.shape.colLen 0 - 1 ∧ j = 0
    then .s else τ.descentPaintL_BM i j

/-- Formula (b) is tested at the second height of the right shape. -/
def countingRB (τ : PBP) (w : PPSet) (i j : ℕ) : DRCSymbol :=
  if τ.γ = .Bplus ∧ 0 ∈ w ∧ τ.rightTest ∧ i = τ.Q.shape.colLen 1 - 1 ∧ j = 0
    then .r else τ.descentPaintR_BM i j

theorem countingB_absent {τ : PBP} (hb : IsB τ.γ) {w : PPSet} (hn : 0 ∉ w) (i j : ℕ) :
    τ.countingLB w i j = τ.nextPaintP i j ∧ τ.countingRB w i j = τ.nextPaintQ i j := by
  rcases hb with hb|hb <;> simp [countingLB,countingRB,hn,hb,nextPaintP,nextPaintQ]

end PBP

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {γ : RootType} {w : PPSet} {τ : PBP}

theorem B_short_iff (hb : PBP.IsB γ) (hw : w ∈ selections dp γ)
    (ht : τ ∈ atSelection dp γ w) :
    τ.P.shape.colLen 0 < τ.Q.shape.colLen 1 ↔ 0 ∈ w := by
  by_cases hz : 0 ∈ w
  · have hd := (mem_primitivePairs dp γ 0).mp (Finset.mem_powerset.mp hw hz)
    obtain ⟨_,hp,hq⟩ := (mem_atSelection _ _ _ _).mp ht
    rw [hp,hq,iff_true_intro hz,iff_true]
    have hr := shapes_pair dp γ w 0
    rcases hb with rfl|rfl <;>
      simp [leftSlot,rightSlot,pairHeights,RootType.pairStart,oddRows,hz] at hr hd <;> omega
  · obtain ⟨ha,_,hc⟩ := B_heights hb ht hz
    have := row_le dp (show 2 ≤ 3 by decide)
    exact iff_of_false (by omega) hz

theorem fallback_B (hb : τ.γ = .Bplus) (hw : w ∈ selections dp .Bplus)
    (ht : τ ∈ atSelection dp .Bplus w) (i j : ℕ) :
    τ.fullDescentPaintL_BpM i j = τ.countingLB w i j ∧
    τ.fullDescentPaintR_BpM i j = τ.countingRB w i j := by
  have hi := B_short_iff (.inl rfl) hw ht
  by_cases hz : 0 ∈ w
  · have hl := hi.mpr hz
    obtain ⟨_,hp,hq⟩ := (mem_atSelection _ _ _ _).mp ht
    have h := SwapB.short (.inl rfl) (P := τ.P.shape) (Q := τ.Q.shape)
      (γ := .Bplus) ⟨τ,hb,rfl,rfl⟩ hl
    change ¬τ.correctB ∧
      (τ.rightTest → τ.descentPaintR_BM (τ.Q.shape.colLen 1 - 1) 0 = .d) at h
    have hn : ¬ (τ.r2_pos ∧ (τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 = .r ∨
        τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 = .d)) := h.1
    constructor
    · simp [PBP.fullDescentPaintL_BpM,PBP.countingLB,hz,hn]
    · by_cases hj : j = 0
      · subst j
        by_cases hc : τ.rightTest
        · have hd := h.2 hc
          by_cases he : i = τ.Q.shape.colLen 1 - 1
          · subst i
            unfold PBP.rightTest at hc
            simp [PBP.fullDescentPaintR_BpM,PBP.countingRB,hb,hz,hc,PBP.rightTest,
              max_eq_right hl.le,hl,hd]
          · simp [PBP.fullDescentPaintR_BpM,PBP.countingRB,he,max_eq_right hl.le]
        · unfold PBP.rightTest at hc
          simp [PBP.fullDescentPaintR_BpM,PBP.countingRB,PBP.rightTest,hc,max_eq_right hl.le]
      · simp [PBP.fullDescentPaintR_BpM,PBP.countingRB,hj]
  · have hl : τ.Q.shape.colLen 1 ≤ τ.P.shape.colLen 0 := le_of_not_gt (mt hi.mp hz)
    have hf : ¬τ.has23_B := by unfold PBP.has23_B; omega
    constructor
    · simp only [PBP.fullDescentPaintL_BpM,PBP.countingLB,PBP.correctB,PBP.r2_pos,hf,hb,hz]
      split_ifs <;> grind
    · simp [PBP.fullDescentPaintR_BpM,PBP.countingRB,hz,hf,not_lt.mpr hl]

end DualPart.Counting
