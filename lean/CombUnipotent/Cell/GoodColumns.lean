import CombUnipotent.Cell.GoodChoices

/-! # Reading (8.9) from the final symbol, including the unpaired columns -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart Orbit
variable {xs : DualPart} {γ : RootType} {w : PPSet}

theorem paired_slots (xs : DualPart) (γ : RootType) (j : ℕ) :
    (goodBoard xs γ).left (leftSlot γ j) =
        (if oddRows γ then pos γ j+1 else pos γ j) ∧
    (goodBoard xs γ).right (rightSlot γ j) =
        (if oddRows γ then pos γ j else pos γ j+1) := by
  cases γ <;> simp [Board.left,Board.right,leftSlot,rightSlot,goodBoard,
    fullGroup,pos,RootType.pairStart,oddRows] <;> omega

theorem paired_initial (h : OrbitInput xs γ) (j : ℕ) :
    (goodBoard xs γ).initial (leftSlot γ j) =
    if oddRows γ = true ∧ pos γ j+1 < xs.length then 1 else 0 := by
  have := h.length_D
  cases γ <;> simp [Board.initial,leftSlot,goodBoard,pos,RootType.pairStart,oddRows] at *
  all_goals split_ifs <;> omega

theorem paired_read (h : OrbitInput xs γ) (hw : w ∈ selections xs γ) (j : ℕ) :
    ((goodBoard xs γ).L (out xs γ w) (leftSlot γ j),
     (goodBoard xs γ).R (out xs γ w) (rightSlot γ j)) =
    ((shapes xs γ w).1.colLen (leftSlot γ j),(shapes xs γ w).2.colLen (rightSlot γ j)) := by
  rw [shapes_pair,Board.L,Board.R,(paired_slots _ _ _).1,(paired_slots _ _ _).2,
    paired_initial h,(rows_at h j).1,(rows_at h j).2]
  have hx := (row_data h (pos γ j)).2
  have hy := (row_data h (pos γ j+1)).2
  have ht := out_pair xs γ w j
  by_cases hj : j ∈ w
  · have he := (primitive_iff h j).mp (mem_powerset.mp hw hj)
    simp only [hj,ite_true,Prod.mk.injEq] at ht
    cases ho : oddRows γ <;>
      simp [ho,hj,pairHeights,ht.1,ht.2] at hx hy he ⊢
    · omega
    · have hp : pos γ j < xs.length := by omega
      simp [he.2,hp] at hx hy ⊢
      omega
  · simp only [hj,ite_false,Prod.mk.injEq] at ht
    cases ho : oddRows γ <;> simp [ho,hj,pairHeights,ht.1,ht.2] at hx hy ⊢
    · omega
    · have hz := (row_data h (pos γ j)).1
      simp only [List.getD] at hz
      split_ifs at * <;> omega

theorem B_first (h : OrbitInput xs γ) (hb : γ = .Bplus ∨ γ = .Bminus) (w : PPSet) :
    (goodBoard xs γ).R (out xs γ w) 0 = (shapes xs γ w).2.colLen 0 := by
  rw [shapes_first_B _ hb]
  have h0 : γ.pairStart 0 = 2 := by rcases hb with rfl|rfl <;> rfl
  have hr : (goodBoard xs γ).right 0 = 0 := by rcases hb with rfl|rfl <;> rfl
  rw [Board.R,hr,out,Function.comp_apply,moved_first h0,halves,row,h.regular]

theorem D_first (h : OrbitInput xs .D) (w : PPSet) :
    (goodBoard xs .D).L (out xs .D w) 0 = (shapes xs .D w).1.colLen 0 := by
  rw [shapes_first_D,Board.L,show (goodBoard xs .D).left 0 = 0 from rfl,
    out,Function.comp_apply,moved_first (γ := .D) rfl,row,h.regular]
  have he := (row_data h 0).2
  have hl := h.length_D rfl
  change (if 0 < xs.length / 2 then 1 else 0) + halves xs 0 = (xs.getD 0 0+1) / 2
  simp only [oddRows, true_and] at he
  split_ifs at * <;> omega

def Reads (b : Board) (u : ℕ → ℕ) (P : Weyl.Pair) :=
  b.L u = P.1.colLen ∧ b.R u = P.2.colLen

theorem Reads.unique {b : Board} {u : ℕ → ℕ} {P Q : Weyl.Pair}
    (hp : Reads b u P) (hq : Reads b u Q) : P = Q := by
  apply Prod.ext
  · ext ⟨i,j⟩
    simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,← hp.1,← hq.1]
  · ext ⟨i,j⟩
    simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,← hp.2,← hq.2]

theorem good_read (h : OrbitInput xs γ) (hw : w ∈ selections xs γ) :
    Reads (goodBoard xs γ) (out xs γ w) (shapes xs γ w) := by
  have hl (j : ℕ) := (Prod.mk.inj (paired_read h hw j)).1
  have hr (j : ℕ) := (Prod.mk.inj (paired_read h hw j)).2
  constructor
  · funext j
    cases γ <;> try exact hl j
    cases j with
    | zero => exact D_first h w
    | succ j => exact hl j
  · funext j
    cases γ <;> try exact hr j
    · cases j with
      | zero => exact B_first h (Or.inl rfl) w
      | succ j => exact hr j
    · cases j with
      | zero => exact B_first h (Or.inr rfl) w
      | succ j => exact hr j

theorem good_output (h : OrbitInput xs γ) (w : Selected xs γ) :
    Reads (goodBoard xs γ) ((goodPaths h w).added (halves xs 0)) (shapes xs γ w.val) := by
  rw [goodPaths_final]
  exact good_read h w.prop

theorem good_support (h : OrbitInput xs γ) (P : Weyl.Pair) :
    (∃ x : GoodPath xs γ, Reads (goodBoard xs γ) (x.added (halves xs 0)) P) ↔
      ∃ w : Selected xs γ, shapes xs γ w.val = P := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨w,rfl⟩ := (goodPaths h).surjective x
    exact ⟨w,(good_output h w).unique hx⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,good_output h w⟩

end BMSZ.Counting.Symbols
