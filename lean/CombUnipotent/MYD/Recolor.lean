import CombUnipotent.MYD.NaiveUnique

/-!
# Recoloring the first column in Lemmas 3.10 and 3.12

Both corrections lower a c at the bottom of the first column to the
highest allowed real letter on the left. The letter must be absent
from that row. No other letters or shapes change.
-/

namespace PBP
open Redistribute

structure Recolor (τ : PBP) (r : ℕ) (x : DRCSymbol) : Prop where
  pos : τ.P.shape.colLen 0 = r+1
  cell : τ.P.paint r 0 = .c
  target : (τ.γ = .M ∧ x = .s) ∨ (τ.γ = .C ∧ x = .r)
  absent : ∀ t j, paintBySide τ.P τ.Q t r j ≠ x

namespace Recolor

variable {τ : PBP} {r : ℕ} {x y : DRCSymbol} (h : Recolor τ r x)

def left : PaintedYoungDiagram where
  shape := τ.P.shape
  paint i j := if i = r ∧ j = 0 then x else τ.P.paint i j
  paint_outside := by
    intro i j hm
    split
    · next he =>
      obtain ⟨rfl,rfl⟩ := he
      exact (hm (τ.P.cell_of_ne_dot (by decide) h.cell)).elim
    · exact τ.P.paint_outside _ _ hm

include h in
theorem allowed : x.allowed τ.γ .L ∧ x ≠ .dot ∧ x.layerOrd < 3 := by
  rcases h.target with ⟨he,rfl⟩ | ⟨he,rfl⟩ <;> rw [he] <;> decide

include h in
theorem above (i : ℕ) (hi : i < r) : (τ.P.paint i 0).layerOrd ≤ x.layerOrd := by
  have hm : (i,0) ∈ τ.P.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by rw [h.pos]; omega)
  have ht := τ.mono_P i 0 r 0 hi.le le_rfl (τ.P.cell_of_ne_dot (by decide) h.cell)
  rw [h.cell] at ht
  have hc : τ.P.paint i 0 ≠ .c := fun hh ↦ hi.ne (τ.col_c_P 0 i r hh h.cell)
  have hs := τ.sym_P i 0 hm
  rcases h.target with ⟨he,rfl⟩ | ⟨he,rfl⟩ <;>
    cases ha : τ.P.paint i 0 <;> simp [he,ha,DRCSymbol.allowed,DRCSymbol.layerOrd] at hs ht hc ⊢

theorem monotone : h.left.layerMonotone := by
  intro i j a b hi hj hm
  have ht := τ.mono_P i j a b hi hj hm
  simp only [left]
  split_ifs with hl hr hr
  · exact le_rfl
  · obtain ⟨rfl,rfl⟩ := hl
    rw [h.cell] at ht
    exact le_trans h.allowed.2.2.le ht
  · obtain ⟨rfl,rfl⟩ := hr
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact h.above i (by omega)
  · exact ht

theorem dots (i j : ℕ) : h.left.paint i j = .dot ↔ τ.P.paint i j = .dot := by
  simp only [left]
  split
  · next he =>
    obtain ⟨rfl,rfl⟩ := he
    simp [h.cell,h.allowed.2.1]
  · rfl

theorem column (hy : 3 ≤ y.layerOrd) (hc : OneColumn τ.P y) : OneColumn h.left y := by
  have keep (i j : ℕ) (he : h.left.paint i j = y) : τ.P.paint i j = y := by
    simp only [left] at he
    split at he
    · have := h.allowed.2.2
      rw [he] at this; omega
    · exact he
  exact fun j i k hi hk ↦ hc j i k (keep i j hi) (keep k j hk)

theorem old_or_new {i j : ℕ} {t : Side} (he : paintBySide h.left τ.Q t i j = y) :
    paintBySide τ.P τ.Q t i j = y ∨ (i = r ∧ t = .L ∧ j = 0 ∧ x = y) := by
  cases t with
  | R => exact Or.inl he
  | L =>
    simp only [paintBySide,left] at he
    split at he
    · next ha => exact Or.inr ⟨ha.1,rfl,ha.2,he⟩
    · exact Or.inl he

theorem row (hr : OneRow τ.P τ.Q y) : OneRow h.left τ.Q y := by
  intro i s t j k hj hk
  rcases h.old_or_new hj with ho | ⟨rfl,rfl,rfl,rfl⟩
  · rcases h.old_or_new hk with hk | ⟨rfl,rfl,rfl,rfl⟩
    · exact hr i s t j k ho hk
    · exact (h.absent s j ho).elim
  · rcases h.old_or_new hk with hk | ⟨_,rfl,rfl,_⟩
    · exact (h.absent t k hk).elim
    · exact ⟨rfl,rfl⟩

def result : PBP where
  γ := τ.γ
  P := h.left
  Q := τ.Q
  sym_P := by
    intro i j hm
    simp only [left]
    split
    · exact h.allowed.1
    · exact τ.sym_P i j hm
  sym_Q := τ.sym_Q
  dot_match := by
    intro i j
    rw [h.dots]
    exact τ.dot_match i j
  mono_P := h.monotone
  mono_Q := τ.mono_Q
  row_s := h.row τ.row_s
  row_r := h.row τ.row_r
  col_c_P := h.column (by decide) τ.col_c_P
  col_c_Q := τ.col_c_Q
  col_d_P := h.column (by decide) τ.col_d_P
  col_d_Q := τ.col_d_Q

end Recolor
end PBP
