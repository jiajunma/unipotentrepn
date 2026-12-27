import CombUnipotent.MYD.LegacySelectionB

/-!
# An infinite family of B⁺ paintings affected by the explicit pair index

For every even first row at least two, the next three rows are all two.
The only primitive pair uses row four and the zero padding. Selecting it
distinguishes the test at slot one from the correct test at slot zero.
-/

noncomputable section
namespace BMSZ.Construction.LegacySelection.BFamily
open DualPart DualPart.Counting
open scoped Classical

def rows (n : ℕ) : DualPart := [2*n+2,2,2,2]

theorem rows_injective : Function.Injective rows := by
  intro n m h
  simp [rows] at h
  omega

theorem orbit (n : ℕ) : OrbitInput (rows n) .Bplus := by
  refine ⟨List.Pairwise.sortedGE ?_,?_,?_,?_,?_⟩ <;>
    simp [rows,GoodParity,oddRows]

theorem indices (n : ℕ) : LegacyAC.indices (rows n) .Bplus = {1} := by
  rw [LegacyAC.indices_eq (orbit n).parity]
  ext i
  rw [mem_primitivePairs,Finset.mem_singleton,row,row,(orbit n).regular]
  by_cases hi : i ≤ 1
  · interval_cases i <;> simp [RootType.pairStart,rows]
  have hl : (rows n).length ≤ RootType.Bplus.pairStart i - 1 := by
    simp [RootType.pairStart,rows]; omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hl]
  omega

theorem selected (n : ℕ) : ({1} : PPSet) ∈ selections (rows n) .Bplus := by
  rw [selections,← LegacyAC.indices_eq (orbit n).parity,indices]
  simp

def L (n : ℕ) := (shapes (rows n) .Bplus {1}).1
def R (n : ℕ) := (shapes (rows n) .Bplus {1}).2

theorem heights (n : ℕ) :
    (L n).colLen 0 = 1 ∧ (L n).colLen 1 = 0 ∧ (R n).colLen 0 = n+1 ∧
    (R n).colLen 1 = 1 ∧ (R n).colLen 2 = 1 ∧ (R n).colLen 3 = 0 := by
  have h₀ := shapes_first_B (rows n) (.inl rfl) {1}
  have h₁ := shapes_pair (rows n) .Bplus {1} 0
  have h₂ := shapes_pair (rows n) .Bplus {1} 1
  have h₃ := shapes_pair (rows n) .Bplus {1} 2
  simp only [row,(orbit n).regular] at h₀ h₁ h₂ h₃
  simp [rows,leftSlot,rightSlot,pairHeights,RootType.pairStart,oddRows] at h₀ h₁ h₂ h₃
  unfold L R rows
  omega

theorem mem_L (n i j : ℕ) : (i,j) ∈ L n ↔ i = 0 ∧ j = 0 := by
  rw [YoungDiagram.mem_iff_lt_colLen]
  obtain ⟨h₀,h₁,_⟩ := heights n
  by_cases hj : j = 0
  · rw [hj,h₀]; omega
  have := (L n).colLen_anti 1 j (by omega)
  omega

theorem mem_R (n i j : ℕ) :
    (i,j) ∈ R n ↔ (j = 0 ∧ i ≤ n) ∨ (0 < j ∧ j ≤ 2 ∧ i = 0) := by
  rw [YoungDiagram.mem_iff_lt_colLen]
  obtain ⟨_,_,h₀,h₁,h₂,h₃⟩ := heights n
  by_cases hj : j ≤ 2
  · interval_cases j <;> simp [h₀,h₁,h₂]
  have := (R n).colLen_anti 3 j (by omega)
  omega

def left (n : ℕ) : PaintedYoungDiagram := .onShape (L n) fun _ _ ↦ .c
def right (n : ℕ) : PaintedYoungDiagram :=
  .onShape (R n) fun _ j ↦ if j = 0 then .r else .d

private theorem no_repeat (n : ℕ) {x : DRCSymbol} (hx : x = .s ∨ x = .r) :
    PBP.Redistribute.NoRepeat (right n) x := by
  intro i j k hj hk
  simp only [right,PaintedYoungDiagram.onShape] at hj hk
  rcases hx with rfl|rfl <;> split_ifs at hj hk
  omega

def painting (n : ℕ) : PBP where
  γ := .Bplus
  P := left n
  Q := right n
  sym_P i j h := by
    change (i,j) ∈ L n at h
    simp [left,PaintedYoungDiagram.onShape,h,DRCSymbol.allowed]
  sym_Q i j h := by
    change (i,j) ∈ R n at h
    simp only [right,PaintedYoungDiagram.onShape,h,ite_true]
    split <;> simp [DRCSymbol.allowed]
  dot_match i j := by
    simp only [left,right,PaintedYoungDiagram.onShape]
    split_ifs <;> simp_all
  mono_P i j u v hi hj hm := by
    change (u,v) ∈ L n at hm
    have ha : (i,j) ∈ L n := (L n).isLowerSet (Prod.mk_le_mk.mpr ⟨hi,hj⟩) hm
    simp [left,PaintedYoungDiagram.onShape,hm,ha]
  mono_Q i j u v hi hj hm := by
    change (u,v) ∈ R n at hm
    have ha : (i,j) ∈ R n := (R n).isLowerSet (Prod.mk_le_mk.mpr ⟨hi,hj⟩) hm
    simp only [right,PaintedYoungDiagram.onShape,hm,ha,ite_true]
    split_ifs <;> simp [DRCSymbol.layerOrd]
    omega
  row_s := PBP.Redistribute.row_right (no_repeat n (.inl rfl))
    (fun _ _ ↦ by simp only [left,PaintedYoungDiagram.onShape]; split <;> simp)
  row_r := PBP.Redistribute.row_right (no_repeat n (.inr rfl))
    (fun _ _ ↦ by simp only [left,PaintedYoungDiagram.onShape]; split <;> simp)
  col_c_P _ _ _ h k := by
    simp only [left,PaintedYoungDiagram.onShape,mem_L] at h k
    split_ifs at h k
    omega
  col_c_Q _ _ _ h _ := by
    simp only [right,PaintedYoungDiagram.onShape] at h
    split_ifs at h
  col_d_P _ _ _ h _ := by
    simp only [left,PaintedYoungDiagram.onShape] at h
    split_ifs at h
  col_d_Q _ _ _ h k := by
    simp only [right,PaintedYoungDiagram.onShape,mem_R] at h k
    split_ifs at h k
    omega

theorem valid (n : ℕ) : painting n ∈ atSelection (rows n) .Bplus {1} :=
  (mem_atSelection _ _ _ _).mpr ⟨rfl,rfl,rfl⟩

def input (n : ℕ) : BD (rows n) true {1} :=
  ⟨painting n,mem_bdList.mpr ⟨rfl,valid n⟩⟩

theorem correct (n : ℕ) : (painting n).correctB := by
  simp [PBP.correctB,painting,left,right,PaintedYoungDiagram.onShape,(heights n).1,mem_R]

/-- The explicit index one is the unique index changing an output cell. -/
theorem discrepancy (n k : ℕ) :
    changedB (x := 2*n+2) (dp := [2,2,2]) (orbit n) (selected n) (input n) k ↔ k = 1 := by
  refine (changedB_iff (x := 2*n+2) (dp := [2,2,2]) (orbit n) (selected n) (input n) k).trans ?_
  change missedB (painting n) {1} k ↔ _
  have hb : (painting n).γ = .Bplus := rfl
  simp [missedB,hb,correct]

/-- Infinitely many distinct orbits admit a legal B⁺ input on which slot one fails. -/
theorem infinitely_many :
    Set.Infinite {d : DualPart | ∃ (x : ℕ) (dp : DualPart) (h : OrbitInput (x :: dp) (bdLabel true))
        (hw : ({1} : PPSet) ∈ selections (x :: dp) (bdLabel true)) (t : BD (x :: dp) true {1}),
      d = x :: dp ∧ t.val.γ = .Bplus ∧ changedB h hw t 1} := by
  apply (Set.infinite_range_of_injective rows_injective).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨2*n+2,[2,2,2],orbit n,selected n,input n,rfl,rfl,(discrepancy n 1).mpr rfl⟩

def output (n : ℕ) : Paintings [2,2,2] .M {1} :=
  bdDescend (x := 2*n+2) (dp := [2,2,2]) (b := true) (orbit n) (selected n) (input n)

/-- At the top left of both shapes, the explicit path returns c and r
where the actual descent returns s and d. -/
theorem cells (n : ℕ) :
    (0,0) ∈ (output n).val.P.shape ∧ (0,0) ∈ (output n).val.Q.shape ∧
    leftB (painting n) {1} 1 0 0 = .c ∧ rightB (painting n) {1} 1 0 0 = .r ∧
    (output n).val.P.paint 0 0 = .s ∧ (output n).val.Q.paint 0 0 = .d := by
  have hb : (painting n).γ = .Bplus := rfl
  have hl : (painting n).P.shape.colLen 0 = 1 := (heights n).1
  have hr : (painting n).Q.shape.colLen 1 = 1 := (heights n).2.2.2.1
  have hq : (0,1) ∈ (painting n).Q.shape := (mem_R _ _ _).2 (by simp)
  have hs := bdDescend_shapes (x := 2*n+2) (dp := [2,2,2]) (b := true)
    (orbit n) (selected n) (input n)
  change (output n).val.P.shape = (painting n).descended.P.shape ∧
    (output n).val.Q.shape = (painting n).descended.Q.shape at hs
  have hm : (0,0) ∈ (output n).val.P.shape := by
    rw [hs.1,(painting n).isDescent_descended.shapeP,PBP.nextShapeP,hb]
    exact (mem_L _ _ _).2 ⟨rfl,rfl⟩
  have hn : (0,0) ∈ (output n).val.Q.shape := by
    rw [hs.2,(painting n).isDescent_descended.shapeQ,PBP.nextShapeQ,hb]
    exact YoungDiagram.mem_shiftLeft.mpr hq
  have ha := (((painting n).naive_B (.inl hb) 0 0).1).symm
  have hc := (PBP.correctB_recolor hb (correct n)).cell
  rw [hl] at hc
  have hd : (painting n).descentPaintR_BM 0 0 = .d := by
    simp only [PBP.descentPaintR_BM,Nat.zero_add,PBP.low_iff (painting n).mono_Q hq]
    simp [painting,right,PaintedYoungDiagram.onShape,mem_R,DRCSymbol.layerOrd]
  have ht : (painting n).rightTest := by
    unfold PBP.rightTest
    rw [hr]
    simpa only [hl] using (correct n).2
  have he := B_cells (x := 2*n+2) (dp := [2,2,2]) (orbit n) (selected n) (input n) 0 0
  refine ⟨hm,hn,?_,?_,(he.1 hm).trans ?_,(he.2 hn).trans ?_⟩
  · simpa [leftB] using ha.trans hc
  · simp [rightB,hb,hr,ht]
  · change (painting n).countingLB {1} 0 0 = .s
    simp [PBP.countingLB,hb,correct,hl]
  · change (painting n).countingRB {1} 0 0 = .d
    simp [PBP.countingRB,hd]

end BMSZ.Construction.LegacySelection.BFamily
