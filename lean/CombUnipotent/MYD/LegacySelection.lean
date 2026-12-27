import CombUnipotent.MYD.LegacyAC
import CombUnipotent.CountingProof.DCells

/-!
# Which primitive index controls the optional type D descent?

The explicit-argument path and the shape fallback in standalone.descent
can be compared on actual paintings of the selected shapes. The family
below has four positive rows, with the second and third rows forming
the only primitive pair.
-/

noncomputable section
namespace BMSZ.Construction.LegacySelection
open DualPart DualPart.Counting
open scoped Classical

/-- The explicit-argument correction, with its tested index left variable. -/
def leftD (τ : PBP) (w : PPSet) (k i j : ℕ) : DRCSymbol :=
  let x := τ.P.shape.colLen 1
  let naive := τ.descentPaintL_DC i j
  if j ≠ 0 then naive
  else if k ∉ w ∧ τ.r2_eq_r3_D ∧ τ.P.paint (x-1) 1 = .c ∧
      ∀ a, x-1 ≤ a → a < τ.P.shape.colLen 0 →
        τ.P.paint a 0 = .r ∨ τ.P.paint a 0 = .d then
    if i = x-1 then .r else naive
  else if k ∈ w ∧ x ≥ 2 ∧ (τ.P.paint (x-2) 0 = .r ∨ τ.P.paint (x-2) 0 = .c) then
    if i = x-2 then .r else if i = x-1 then τ.P.paint (x-2) 0 else naive
  else naive

theorem fallback {x : ℕ} {dp : DualPart} {w : PPSet} (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) (i j : ℕ) :
    leftD t.val w 0 i j = t.val.fullDescentPaintL_DC i j := by
  have he := D_has23_iff h hw t
  have hl := Nat.add_sub_of_le (PBP.dotScolLen_le_colLen t.val.P t.val.mono_P 1)
  simp only [leftD,PBP.fullDescentPaintL_DC,he,hl]

theorem agrees_of_same_test {x : ℕ} {dp : DualPart} {w : PPSet}
    (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) (i j : ℕ)
    (htest : 1 ∈ w ↔ 0 ∈ w) :
    leftD t.val w 1 i j = t.val.fullDescentPaintL_DC i j := by
  rw [← fallback h hw t]
  simp only [leftD,htest]

theorem fixed_cells {x : ℕ} {dp : DualPart} {w : PPSet} (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) (i j : ℕ)
    (hm : (i,j) ∈ (bdDescend h hw t).val.P.shape) :
    (bdDescend h hw t).val.P.paint i j = leftD t.val w 0 i j :=
  ((D_cells h hw t i j).1 hm).trans (fallback h hw t i j).symm

def rows (n : ℕ) : DualPart := [2*n+3,2*n+3,1,1]

theorem orbit (n : ℕ) : OrbitInput (rows n) .D := by
  refine ⟨List.Pairwise.sortedGE ?_,?_,?_,?_,?_⟩ <;>
    simp [rows,GoodParity,oddRows]

theorem indices (n : ℕ) : LegacyAC.indices (rows n) .D = {0} := by
  rw [LegacyAC.indices_eq (orbit n).parity]
  ext i
  rw [mem_primitivePairs,Finset.mem_singleton,row,row,(orbit n).regular]
  by_cases hi : i ≤ 1
  · interval_cases i <;> simp [RootType.pairStart,rows]
  have hl : (rows n).length ≤ RootType.D.pairStart i - 1 := by
    simp [RootType.pairStart,rows]; omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hl]
  omega

theorem selected (n : ℕ) : ({0} : PPSet) ∈ selections (rows n) .D := by
  rw [selections,← LegacyAC.indices_eq (orbit n).parity,indices]
  simp

def P (n : ℕ) := (shapes (rows n) .D {0}).1
def Q (n : ℕ) := (shapes (rows n) .D {0}).2

theorem heights (n : ℕ) :
    (P n).colLen 0 = n+2 ∧ (P n).colLen 1 = n+2 ∧
      (P n).colLen 2 = 0 ∧ (Q n).colLen 0 = 0 := by
  have h₀ := shapes_first_D (rows n) {0}
  have h₁ := shapes_pair (rows n) .D {0} 0
  have h₂ := shapes_pair (rows n) .D {0} 1
  simp only [row,(orbit n).regular] at h₀ h₁ h₂
  simp [rows,leftSlot,rightSlot,pairHeights,RootType.pairStart,oddRows] at h₀ h₁ h₂
  unfold P Q rows
  omega

theorem left_mem (n i j : ℕ) : (i,j) ∈ P n ↔ i < n+2 ∧ j < 2 := by
  rw [YoungDiagram.mem_iff_lt_colLen]
  obtain ⟨h₀,h₁,h₂,_⟩ := heights n
  by_cases hj : j < 2
  · interval_cases j <;> simp [h₀,h₁]
  have := (P n).colLen_anti 2 j (by omega)
  omega

theorem right_empty (n i j : ℕ) : (i,j) ∉ Q n := by
  rw [YoungDiagram.mem_iff_lt_colLen]
  have := (Q n).colLen_anti 0 j (by omega)
  have := (heights n).2.2.2
  omega

/-- In column notation the two words are s^n r d and r^n c d. -/
def letter (n i j : ℕ) : DRCSymbol :=
  if i > n then .d
  else if j = 0 then (if i < n then .s else .r)
  else if i < n then .r else .c

def left (n : ℕ) : PaintedYoungDiagram := .onShape (P n) (letter n)
def right (n : ℕ) : PaintedYoungDiagram := ⟨Q n,fun _ _ ↦ .dot,fun _ _ _ ↦ rfl⟩

theorem inside {n i j : ℕ} (h : (i,j) ∈ P n) : (left n).paint i j = letter n i j := by
  simp [left,PaintedYoungDiagram.onShape,h]

theorem mono (n : ℕ) : (left n).layerMonotone := by
  intro i j u v hi hj hm
  have hu : (u,v) ∈ P n := hm
  rw [inside ((P n).isLowerSet (Prod.mk_le_mk.mpr ⟨hi,hj⟩) hu),inside hu]
  unfold letter
  split_ifs <;> simp [DRCSymbol.layerOrd] <;> omega

theorem no_repeat (n : ℕ) {x : DRCSymbol} (hx : x = .s ∨ x = .r) :
    PBP.Redistribute.NoRepeat (left n) x := by
  intro i j k hj hk
  simp only [left,PaintedYoungDiagram.onShape,left_mem,letter] at hj hk
  rcases hx with rfl|rfl <;> split_ifs at hj hk <;> omega

theorem one_per_col (n : ℕ) {x : DRCSymbol} (hx : x = .c ∨ x = .d) {i j k : ℕ}
    (hi : (left n).paint i k = x) (hj : (left n).paint j k = x) : i = j := by
  simp only [left,PaintedYoungDiagram.onShape,left_mem,letter] at hi hj
  rcases hx with rfl|rfl <;> split_ifs at hi hj <;> omega

def painting (n : ℕ) : PBP where
  γ := .D
  P := left n
  Q := right n
  sym_P _ _ _ := trivial
  sym_Q _ _ _ := rfl
  dot_match i j := by
    change ((i,j) ∈ P n ∧ (left n).paint i j = .dot) ↔ ((i,j) ∈ Q n ∧ _)
    simp [right_empty,left,PaintedYoungDiagram.onShape,letter]
    split_ifs <;> simp_all
  mono_P := mono n
  mono_Q _ _ _ _ _ _ _ := le_rfl
  row_s := PBP.Redistribute.row_left (no_repeat n (.inl rfl)) (fun _ _ ↦ by simp [right])
  row_r := PBP.Redistribute.row_left (no_repeat n (.inr rfl)) (fun _ _ ↦ by simp [right])
  col_c_P _ _ _ := one_per_col n (.inl rfl)
  col_c_Q _ _ _ hc _ := by cases hc
  col_d_P _ _ _ := one_per_col n (.inr rfl)
  col_d_Q _ _ _ hd _ := by cases hd

theorem valid (n : ℕ) : painting n ∈ atSelection (rows n) .D {0} :=
  (mem_atSelection _ _ _ _).mpr ⟨rfl,rfl,rfl⟩

def input (n : ℕ) : BD (rows n) false {0} :=
  ⟨painting n,valid n⟩

def output (n : ℕ) : Paintings [2*n+3,1,1] .C {0} :=
  bdDescend (x := 2*n+3) (dp := [2*n+3,1,1]) (b := false)
    (orbit n) (selected n) (input n)

theorem output_mem {n i : ℕ} (h : i < n+2) : (i,0) ∈ (output n).val.P.shape := by
  have hs : (output n).val.P.shape = (shapes [2*n+3,1,1] .C {0}).1 :=
    (output n).property.2.1
  rw [hs,(D_shapes (x := 2*n+3) (dp := [2*n+3,1,1]) (orbit n) (input n)).1,
    YoungDiagram.mem_shiftLeft]
  exact (left_mem n i 1).2 ⟨h,by decide⟩

theorem output_eq {n i : ℕ} (h : i < n+2) :
    (output n).val.P.paint i 0 = leftD (painting n) {0} 0 i 0 :=
  fixed_cells (x := 2*n+3) (dp := [2*n+3,1,1]) (orbit n) (selected n)
    (input n) i 0 (output_mem h)

theorem naive {n i : ℕ} (h : i < n+2) :
    (painting n).descentPaintL_DC i 0 = letter n i 1 := by
  have hm : (i,1) ∈ P n := (left_mem _ _ _).2 ⟨h,by decide⟩
  change (if i < PBP.dotScolLen (left n) 1 then .dot else (left n).paint i 1) = _
  simp only [PBP.low_iff (mono n) hm,inside hm]
  unfold letter
  split_ifs <;> simp_all [DRCSymbol.layerOrd]

/-- The explicit selection tests the wrong index, leaving the last two entries unchanged. -/
theorem explicit (n : ℕ) :
    leftD (painting n) {0} 1 n 0 = .c ∧ leftD (painting n) {0} 1 (n+1) 0 = .d := by
  have hp : (painting n).P.shape.colLen 1 = n+2 := (heights n).2.1
  have hq : (painting n).Q.shape.colLen 0 = 0 := (heights n).2.2.2
  simp [leftD,PBP.r2_eq_r3_D,hp,hq,naive (n := n) (i := n) (by omega),
    naive (n := n) (i := n+1) (by omega),letter]

/-- In genuine Counting descent the last two entries are both r. -/
theorem genuine (n : ℕ) :
    (output n).val.P.paint n 0 = .r ∧ (output n).val.P.paint (n+1) 0 = .r := by
  have hp : (painting n).P.shape.colLen 1 = n+2 := (heights n).2.1
  have hr : (painting n).P.paint n 0 = .r := by
    change (left n).paint n 0 = _
    rw [inside ((left_mem _ _ _).2 ⟨by omega,by decide⟩)]
    simp [letter]
  rw [output_eq (by omega),output_eq (by omega)]
  simp [leftD,hp,hr]

theorem prefix_eq {n i : ℕ} (h : i < n) :
    leftD (painting n) {0} 1 i 0 = .r ∧ (output n).val.P.paint i 0 = .r := by
  have hp : (painting n).P.shape.colLen 1 = n+2 := (heights n).2.1
  have hq : (painting n).Q.shape.colLen 0 = 0 := (heights n).2.2.2
  have hi : i < n+2 := by omega
  rw [output_eq hi]
  simp [leftD,PBP.r2_eq_r3_D,hp,hq,naive hi,letter,h,show ¬i > n by omega,
    show i ≠ n by omega,show i ≠ n+1 by omega]

theorem discrepancy (n : ℕ) :
    ∀ i, n ≤ i → i < n+2 → (i,0) ∈ (output n).val.P.shape ∧
      leftD (painting n) {0} 1 i 0 ≠ (output n).val.P.paint i 0 := by
  intro i hi hk
  refine ⟨output_mem hk,?_⟩
  rcases (show i = n ∨ i = n+1 by omega) with rfl|rfl
  · rw [(explicit i).1,(genuine i).1]
    simp
  · rw [(explicit n).2,(genuine n).2]
    simp

end BMSZ.Construction.LegacySelection
