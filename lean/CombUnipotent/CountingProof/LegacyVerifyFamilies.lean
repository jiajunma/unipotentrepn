import CombUnipotent.CountingProof.LegacyVerify
import CombUnipotent.Orbit.BV

/-! # False positives on genuine special shapes of all ordinary types -/

namespace PBP.LegacyVerify
open Redistribute DualPart

variable {P Q : YoungDiagram} {γ : RootType} {n j : ℕ} {x y : DRCSymbol}

private theorem thin (h : P.colLen 1 = 0) (hj : j ≠ 0) : P.colLen j = 0 := by
  have := P.colLen_anti 1 j (by omega)
  omega

private theorem thin_strips {D : PaintedYoungDiagram} (h : D.shape.colLen 1 = 0) : strips D := by
  intro k _ i j hij
  by_cases hj : j = 0
  · rw [show i = j by omega]
  · rw [height,thin h hj,trim]
    exact Nat.zero_le _

private theorem thin_row {D : PaintedYoungDiagram} (h : D.shape.colLen 1 = 0)
    (hx : x ≠ .dot) : NoRepeat D x := by
  intro i j k hj hk
  have aux (l : ℕ) (hl : D.paint i l = x) : l = 0 := by
    have hi := YoungDiagram.mem_iff_lt_colLen.mp (D.cell_of_ne_dot hx hl)
    by_contra hn
    rw [thin h hn] at hi
    contradiction
  exact (aux _ hj).trans (aux _ hk).symm

private def white (P : YoungDiagram) : PaintedYoungDiagram := ⟨P,fun _ _ ↦ .dot,fun _ _ _ ↦ rfl⟩

/-- A single non-dot letter above a block of dots. -/
private def firstInk (P : YoungDiagram) (x : DRCSymbol) : PaintedYoungDiagram :=
  .onShape P (fun i _ ↦ if i = 0 then x else .dot)

private theorem firstInk_col (hy : y ≠ .dot) : OneColumn (firstInk P x) y := by
  intro j i k hi hk
  simp only [firstInk,PaintedYoungDiagram.onShape] at hi hk
  split_ifs at hi hk <;> grind

private theorem dots_white (P : YoungDiagram) (j : ℕ) :
    dots (white P) j = Finset.range (P.colLen j) := by
  ext i
  simp [dots,white]

private theorem dots_ink (P : YoungDiagram) (j : ℕ) (hx : x ≠ .dot) :
    dots (firstInk P x) j = (Finset.range (P.colLen j)).erase 0 := by
  ext i
  rw [mem_dots,Finset.mem_erase,Finset.mem_range]
  simp only [firstInk,PaintedYoungDiagram.onShape,YoungDiagram.mem_iff_lt_colLen]
  split_ifs <;> grind

private theorem dots_equal (hp : P.colLen 1 = 0) (hq : Q.colLen 1 = 0)
    (hd : P.colLen 0 = Q.colLen 0 + 1) (hx : x ≠ .dot) (j : ℕ) :
    (dots (firstInk P x) j).card = (dots (white Q) j).card := by
  rw [dots_ink _ _ hx,dots_white]
  by_cases hj : j = 0
  · rw [hj,hd,Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos _)),
      Finset.card_range,Finset.card_range]
    rfl
  · simp [thin hp hj,thin hq hj]

private theorem inversion (hp : 1 < P.colLen 0) (hx : x ≠ .dot) :
    ¬ ordered (firstInk P x) := by
  intro ho
  have h₁ : (1,0) ∈ P := YoungDiagram.mem_iff_lt_colLen.mpr hp
  have h₀ : (0,0) ∈ P := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have he := ho 0 1 0 (by decide) h₁
  simp [firstInk,PaintedYoungDiagram.onShape,h₁,h₀] at he
  cases x <;> contradiction

private theorem ink_left (hp : P.colLen 1 = 0) (hq : Q.colLen 1 = 0)
    (hd : P.colLen 0 = Q.colLen 0 + 1) (hx : x ≠ .dot) (ha : x.allowed γ .L) :
    Raw γ (firstInk P x) (white Q) where
  left i j hm := by
    simp only [firstInk,PaintedYoungDiagram.onShape,ite_eq_left (show (i,j) ∈ P from hm)]
    split
    · exact ha
    · exact dot_allowed
  right _ _ _ := dot_allowed
  counts := dots_equal hp hq hd hx
  row_s := row_left (thin_row hp (by decide)) (fun _ _ ↦ by simp [white])
  row_r := row_left (thin_row hp (by decide)) (fun _ _ ↦ by simp [white])
  col_c_P := firstInk_col (by decide)
  col_d_P := firstInk_col (by decide)
  col_c_Q _ _ _ h _ := by cases h
  col_d_Q _ _ _ h _ := by cases h
  strip_P := thin_strips hp
  strip_Q := thin_strips hq

private theorem ink_right (hp : P.colLen 1 = 0) (hq : Q.colLen 1 = 0)
    (hd : Q.colLen 0 = P.colLen 0 + 1) (hx : x ≠ .dot) (ha : x.allowed γ .R) :
    Raw γ (white P) (firstInk Q x) where
  left _ _ _ := dot_allowed
  right i j hm := by
    simp only [firstInk,PaintedYoungDiagram.onShape,ite_eq_left (show (i,j) ∈ Q from hm)]
    split
    · exact ha
    · exact dot_allowed
  counts j := (dots_equal hq hp hd hx j).symm
  row_s := row_right (thin_row hq (by decide)) (fun _ _ ↦ by simp [white])
  row_r := row_right (thin_row hq (by decide)) (fun _ _ ↦ by simp [white])
  col_c_Q := firstInk_col (by decide)
  col_d_Q := firstInk_col (by decide)
  col_c_P _ _ _ h _ := by cases h
  col_d_P _ _ _ h _ := by cases h
  strip_P := thin_strips hp
  strip_Q := thin_strips hq

/-- The underlying partition for each of the two B labels, C, D and M. -/
def rows (n : ℕ) : RootType → DualPart
  | .Bplus | .Bminus | .M => [2*n+2,2*n]
  | .C => [2*n+1,2*n+1,1]
  | .D => [2*n+1,2*n+1]

theorem rows_valid (hn : 0 < n) (γ : RootType) : OrbitInput (rows n γ) γ := by
  cases γ <;> refine ⟨List.Pairwise.sortedGE ?_,?_,?_,?_,?_⟩ <;>
    simp [rows,GoodParity,oddRows] <;> omega

theorem rows_shapes (hn : 0 < n) (γ : RootType) :
    let s := shapes (rows n γ) γ ∅
    s.1.colLen 1 = 0 ∧ s.2.colLen 1 = 0 ∧
      if γ = .Bplus ∨ γ = .Bminus then s.1.colLen 0 = n ∧ s.2.colLen 0 = n+1
      else s.1.colLen 0 = n+1 ∧ s.2.colLen 0 = n := by
  have h := rows_valid hn γ
  have h₁ := shapes_pair (rows n γ) γ ∅ 0
  have h₂ := shapes_pair (rows n γ) γ ∅ 1
  have hb := fun h ↦ shapes_first_B (rows n γ) (γ := γ) h ∅
  have hd := shapes_first_D (rows n γ) ∅
  cases γ <;> first | specialize hb (Or.inl rfl) | specialize hb (Or.inr rfl) | clear hb
  all_goals
    simp [row,h.regular] at *
    simp [rows,leftSlot,rightSlot,RootType.pairStart,pairHeights,oddRows] at *
    omega

private theorem unequal (hp : P.colLen 0 = n+1) (hq : Q.colLen 0 = n)
    (hn : 0 < n) (hx : x ≠ .dot) :
    dots (firstInk P x) 0 ≠ dots (white Q) 0 := by
  rw [dots_ink _ _ hx,dots_white,hp,hq]
  intro he
  have h₀ : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  rw [← he] at h₀
  exact (Finset.notMem_erase _ _) h₀

/-- Every ordinary label admits arbitrarily large special shapes on
which the old checker accepts a mismatch of the actual dot positions. -/
theorem false_positive (hn : 0 < n) (γ : RootType) :
    OrbitInput (rows n γ) γ ∧
    ∃ P Q : PaintedYoungDiagram,
      P.shape = (shapes (rows n γ) γ ∅).1 ∧ Q.shape = (shapes (rows n γ) γ ∅).2 ∧
      Raw γ P Q ∧ dots P 0 ≠ dots Q 0 ∧ checkPaint γ P Q = none := by
  refine ⟨rows_valid hn γ,?_⟩
  let P := (shapes (rows n γ) γ ∅).1
  let Q := (shapes (rows n γ) γ ∅).2
  obtain ⟨hp,hq,hs⟩ := rows_shapes hn γ
  split at hs
  · next h =>
    have ha : DRCSymbol.r.allowed γ .R := by rcases h with rfl|rfl <;> decide
    have hd : Q.colLen 0 = P.colLen 0 + 1 := hs.2.trans (congrArg Nat.succ hs.1.symm)
    have hr := ink_right hp hq hd (by decide) ha
    refine ⟨white P,firstInk Q .r,rfl,rfl,hr,(unequal hs.2 hs.1 hn (by decide)).symm,?_⟩
    exact (false_positive_iff hr).mpr (.inr (inversion (by rw [hs.2]; omega) (by decide)))
  · next h =>
    let x : DRCSymbol := if γ = .M then .s else .r
    have ha : x.allowed γ .L := by cases γ <;> simp_all [x,DRCSymbol.allowed]
    have hx : x ≠ .dot := by unfold x; split <;> decide
    have hd : P.colLen 0 = Q.colLen 0 + 1 := hs.1.trans (congrArg Nat.succ hs.2.symm)
    have hr := ink_left hp hq hd hx ha
    refine ⟨firstInk P x,white Q,rfl,rfl,hr,unequal hs.1 hs.2 hn hx,?_⟩
    exact (false_positive_iff hr).mpr (.inl (inversion (by rw [hs.1]; omega) hx))

end PBP.LegacyVerify
