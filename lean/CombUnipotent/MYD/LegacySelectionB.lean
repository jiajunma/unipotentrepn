import CombUnipotent.MYD.LegacySelection
import CombUnipotent.MYD.AlgorithmTail
import CombUnipotent.CountingProof.BCells

/-!
# Effect of the explicit pair index on the type B descent

The additional right-column correction survives the explicit argument.
It matters when the left column is short. We compare both columns with
the actual selected descent, including the diagrams carrying the minus sign.
-/

noncomputable section
namespace BMSZ.Construction.LegacySelection
open DualPart DualPart.Counting

variable {τ : PBP} {w : PPSet} {dp : DualPart} {x : ℕ}

/-- The left update if the caller tests slot `k`. -/
def leftB (τ : PBP) (w : PPSet) (k i j : ℕ) : DRCSymbol :=
  if τ.γ = .Bplus ∧ k ∉ w ∧ τ.correctB ∧ i = τ.P.shape.colLen 0 - 1 ∧ j = 0 then
    .s
  else τ.descentPaintL_BM i j

/-- On the last right cell the second update can turn a remaining d into r. -/
def rightB (τ : PBP) (w : PPSet) (k i j : ℕ) : DRCSymbol :=
  let n := τ.Q.shape.colLen 1
  let naive := τ.descentPaintR_BM i j
  if τ.γ = .Bplus ∧ 0 < n ∧ τ.rightTest ∧ i = n - 1 ∧ j = 0 ∧
      (k ∈ w ∨ τ.P.shape.colLen 0 < n ∧ naive = .d) then
    .r
  else naive

/-- A positive test at or above the longer left boundary forces case (a). -/
theorem right_forces_left (hb : τ.γ = .Bplus)
    (hn : 0 < τ.Q.shape.colLen 1) (hl : τ.Q.shape.colLen 1 ≤ τ.P.shape.colLen 0)
    (ht : τ.rightTest) : τ.correctB := by
  rcases hl.eq_or_lt with he|he
  · unfold PBP.correctB
    rw [← he]
    exact ⟨hn,ht⟩
  · have hi : τ.Q.shape.colLen 1 - 1 + 1 < τ.P.shape.colLen 0 := by omega
    have hp := PBP.upper_dot_B (τ := τ) (.inl hb) hi
    have hq := ((τ.dot_match _ _).mp ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega),hp⟩).2
    simp [PBP.rightTest,hq] at ht

/-- For a short left column even a missed selection is repaired by the last test. -/
theorem shortB (hb : τ.γ = .Bplus) (hs : τ.P.shape.colLen 0 < τ.Q.shape.colLen 1)
    (hz : 0 ∈ w) (k i j : ℕ) :
    leftB τ w k i j = τ.countingLB w i j ∧ rightB τ w k i j = τ.countingRB w i j := by
  have h := SwapB.short (.inl rfl) (P := τ.P.shape) (Q := τ.Q.shape)
    (γ := .Bplus) ⟨τ,hb,rfl,rfl⟩ hs
  change ¬τ.correctB ∧
    (τ.rightTest → τ.descentPaintR_BM (τ.Q.shape.colLen 1 - 1) 0 = .d) at h
  have hn : 0 < τ.Q.shape.colLen 1 := by omega
  refine ⟨by simp [leftB,PBP.countingLB,h.1],?_⟩
  by_cases ht : τ.rightTest
  · by_cases hi : i = τ.Q.shape.colLen 1 - 1 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := hi
      simp [rightB,PBP.countingRB,ht,hb,hz,hs,hn,h.2 ht]
    · simp only [rightB,PBP.countingRB]
      split_ifs <;> grind
  · simp [rightB,PBP.countingRB,ht]

def missedB (τ : PBP) (w : PPSet) (k : ℕ) : Prop :=
  τ.γ = .Bplus ∧ 0 ∉ w ∧ k ∈ w ∧ τ.correctB

theorem agreesB {k : ℕ} (hw : w ∈ selections dp (bdLabel true)) (t : BD dp true w)
    (hm : ¬missedB t.val w k) (i j : ℕ) :
    leftB t.val w k i j = t.val.countingLB w i j ∧
    rightB t.val w k i j = t.val.countingRB w i j := by
  by_cases hb : t.val.γ = .Bplus
  · have ht := (mem_bdList.mp t.property).2
    rw [hb] at ht
    have hs := B_short_iff (.inl rfl) hw ht
    by_cases hz : 0 ∈ w
    · exact shortB hb (hs.mpr hz) hz k i j
    have hl := le_of_not_gt (mt hs.mp hz)
    by_cases hk : k ∈ w
    · have hc : ¬t.val.correctB := fun h ↦ hm ⟨hb,hz,hk,h⟩
      have hf : ¬(0 < t.val.Q.shape.colLen 1 ∧ t.val.rightTest) :=
        fun h ↦ hc (right_forces_left hb h.1 hl h.2)
      simp only [leftB,rightB,PBP.countingLB,PBP.countingRB]
      constructor <;> split_ifs <;> grind
    · simp [leftB,rightB,PBP.countingLB,PBP.countingRB,hz,hk,not_lt.mpr hl]
  · simp [leftB,rightB,PBP.countingLB,PBP.countingRB,hb]

/-- A disagreement is witnessed on a box of one of the two output shapes. -/
def changedB (h : OrbitInput (x :: dp) (bdLabel true))
    (hw : w ∈ selections (x :: dp) (bdLabel true)) (t : BD (x :: dp) true w) (k : ℕ) : Prop :=
  let out := (bdDescend h hw t).val
  (∃ i j, (i,j) ∈ out.P.shape ∧ leftB t.val w k i j ≠ out.P.paint i j) ∨
  (∃ i j, (i,j) ∈ out.Q.shape ∧ rightB t.val w k i j ≠ out.Q.paint i j)

theorem changedB_iff (h : OrbitInput (x :: dp) (bdLabel true))
    (hw : w ∈ selections (x :: dp) (bdLabel true)) (t : BD (x :: dp) true w) (k : ℕ) :
    changedB h hw t k ↔ missedB t.val w k := by
  constructor
  · intro hd
    by_contra hm
    rcases hd with ⟨i,j,hi,he⟩ | ⟨i,j,hi,he⟩
    · exact he ((agreesB hw t hm i j).1.trans ((B_cells h hw t i j).1 hi).symm)
    · exact he ((agreesB hw t hm i j).2.trans ((B_cells h hw t i j).2 hi).symm)
  · rintro ⟨hb,hz,hk,hc⟩
    let i := t.val.P.shape.colLen 0 - 1
    have hi : (i,0) ∈ (bdDescend h hw t).val.P.shape := by
      rw [(bdDescend_shapes h hw t).1,t.val.isDescent_descended.shapeP,PBP.nextShapeP,hb]
      have hp : 0 < t.val.P.shape.colLen 0 := hc.1
      simp only [PBP.descentSide,reduceCtorEq,ite_false,YoungDiagram.mem_iff_lt_colLen]
      unfold i
      omega
    have ha : t.val.descentPaintL_BM i 0 = .c :=
      ((t.val.naive_B (.inl hb) i 0).1).symm.trans (PBP.correctB_recolor hb hc).cell
    refine .inl ⟨i,0,hi,?_⟩
    rw [(B_cells h hw t i 0).1 hi]
    unfold i at ha ⊢
    simp [leftB,PBP.countingLB,hb,hk,hz,hc,ha]

theorem fixedB (h : OrbitInput (x :: dp) (bdLabel true))
    (hw : w ∈ selections (x :: dp) (bdLabel true)) (t : BD (x :: dp) true w) :
    ¬changedB h hw t 0 := by
  rw [changedB_iff]
  unfold missedB
  tauto

end BMSZ.Construction.LegacySelection
