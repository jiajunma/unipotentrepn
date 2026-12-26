import CombUnipotent.Specht.RowTransport

/-! # Adjacent diagrams with all rows even -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

def EvenRows (Q : YoungDiagram) : Prop := ∀ i, Q.rowLen i % 2 = 0

def round (Q : YoungDiagram) (b : Bool) : YoungDiagram :=
  drawRows (fun i ↦ 2 * ((Q.rowLen i + b.toNat) / 2))
    (fun i j h ↦ Nat.mul_le_mul_left _ (Nat.div_le_div_right
      (Nat.add_le_add_right (Q.rowLen_anti i j h) _))) (Q.colLen 0)

theorem round_len (Q : YoungDiagram) (b : Bool) (i : ℕ) :
    (round Q b).rowLen i = 2 * ((Q.rowLen i + b.toNat) / 2) := by
  apply drawRows_row
  intro j hj
  rw [TypeA.row_zero hj]
  cases b <;> rfl

theorem even_round (Q : YoungDiagram) (b : Bool) : EvenRows (round Q b) :=
  fun i ↦ by rw [round_len]; omega

theorem round_le (Q : YoungDiagram) : round Q false ≤ Q := by
  rintro ⟨i,j⟩ h
  rw [YoungDiagram.mem_iff_lt_rowLen,round_len] at h
  rw [YoungDiagram.mem_iff_lt_rowLen]
  simp only [Bool.toNat_false] at h
  omega

theorem le_round (Q : YoungDiagram) : Q ≤ round Q true := by
  rintro ⟨i,j⟩ h
  rw [YoungDiagram.mem_iff_lt_rowLen] at h
  rw [YoungDiagram.mem_iff_lt_rowLen,round_len]
  simp only [Bool.toNat_true]
  omega

theorem round_size (Q : YoungDiagram) :
    (round Q false).card + (round Q true).card = Q.card + Q.card := by
  let n := Q.colLen 0 + (round Q false).colLen 0 + (round Q true).colLen 0
  have hp : (round Q false).colLen 0 ≤ n := by unfold n; omega
  have hr : (round Q true).colLen 0 ≤ n := by unfold n; omega
  have hq : Q.colLen 0 ≤ n := by unfold n; omega
  rw [row_sum hp,row_sum hr,row_sum hq,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [round_len,Bool.toNat_false,Bool.toNat_true]
  omega

theorem singleton_strip (h : P ≤ Q) (he : P.card + 1 = Q.card) : Horizontal P Q := by
  have hsd : #(Q.cells \ P.cells) = 1 := by
    rw [card_sdiff_of_subset h]
    change Q.card - P.card = 1
    omega
  obtain ⟨c,hc⟩ := card_eq_one.mp hsd
  apply horizontal_cells.mpr
  refine ⟨h,fun x hx nx y hy ny _ ↦ ?_⟩
  have ex : x ∈ Q.cells \ P.cells := mem_sdiff.mpr ⟨hx,nx⟩
  have ey : y ∈ Q.cells \ P.cells := mem_sdiff.mpr ⟨hy,ny⟩
  rw [hc,mem_singleton] at ex ey
  exact ex.trans ey.symm

theorem one_row (h : P ≤ Q) (he : P.card + 1 = Q.card) (i : ℕ) :
    P.rowLen i ≤ Q.rowLen i ∧ Q.rowLen i ≤ P.rowLen i + 1 := by
  have ht : P.transpose ≤ Q.transpose := by
    intro x hx
    exact YoungDiagram.mem_transpose.mpr (h (YoungDiagram.mem_transpose.mp hx))
  have hs := singleton_strip ht (by simpa using he) i
  simpa using hs

theorem round_down (hp : EvenRows P) (h : P ≤ Q) (he : P.card + 1 = Q.card) :
    round Q false = P := by
  apply rows_ext
  intro i
  rw [round_len,Bool.toNat_false]
  have := hp i
  have := one_row h he i
  omega

theorem round_up (hq : EvenRows Q) (h : P ≤ Q) (he : P.card + 1 = Q.card) :
    round P true = Q := by
  apply rows_ext
  intro i
  rw [round_len,Bool.toNat_true]
  have := hq i
  have := one_row h he i
  omega

end BMSZ.Counting.Matching
