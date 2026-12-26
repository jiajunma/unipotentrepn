import CombUnipotent.Cell.ShapeRows
import CombUnipotent.Specht.Predecessors

/-! # The row moment, minimal supports and addition of rows -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Orbit Symbols

variable {P Q R : YoungDiagram} {p q : Weyl.Pair} {n h : ℕ}

def moment (P : YoungDiagram) := ∑ c ∈ P.cells, c.1

theorem moment_cast (P : YoungDiagram) : (moment P : ℤ) = rowMoment P := by
  simp only [moment, rowMoment, Nat.cast_sum]

def stair (h : ℕ) := ∑ i ∈ range h, i

theorem twice_stair (h : ℕ) : 2 * stair h = h * (h-1) := by
  rw [mul_comm]
  exact sum_range_id_mul_two h

/-- The first h indices are the unique set of h different nonnegative
integers with sum at most h(h-1)/2. -/
theorem minimum_indices (s : Finset ℕ) (hs : s.card = h) :
    stair h ≤ ∑ i ∈ s, i ∧ ((∑ i ∈ s, i) ≤ stair h → s = range h) := by
  let w (i : ℕ) : ℤ := 2 * (h : ℤ) - 2 * i - 1
  have hp (i : ℕ) (hi : i ∈ range h) : 0 < w i := by
    have := mem_range.mp hi
    unfold w
    omega
  have hn (i : ℕ) (hi : i ∉ range h) : w i < 0 := by
    have := mt mem_range.mpr hi
    unfold w
    omega
  have he (t : Finset ℕ) (ht : t.card = h) :
      (∑ i ∈ t, w i) = (h : ℤ) * (2*h) - 2 * ((∑ i ∈ t, i : ℕ) : ℤ) - h := by
    simp only [w, sum_sub_distrib, sum_const, ht, nsmul_eq_mul, ← mul_sum, Nat.cast_sum, mul_one]
  have ht := finset_signed_sum_le s (range h) w
    (fun i hi ↦ (hp i hi).le) (fun i hi ↦ (hn i hi).le)
  rw [he s hs, he _ (card_range h)] at ht
  unfold stair
  refine ⟨by omega, fun hh ↦ finset_eq_of_signed_sum s (range h) w hp hn ?_⟩
  rw [he s hs, he _ (card_range h)]
  omega

theorem row_moment (hn : P.colLen 0 ≤ n) :
    moment P = ∑ i ∈ range n, i * P.rowLen i := by
  have hc : ∀ c ∈ P.cells, c.1 ∈ range n := by
    rintro ⟨i,j⟩ hij
    exact mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hij).trans_le
      ((P.colLen_anti 0 j (Nat.zero_le _)).trans hn))
  rw [moment, ← sum_fiberwise_of_maps_to hc]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [YoungDiagram.rowLen_eq_card, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun c hc ↦ (mem_filter.mp hc).2

theorem add_moment (P Q : YoungDiagram) : moment (addRows P Q) = moment P + moment Q := by
  let n := P.colLen 0 + Q.colLen 0 + (addRows P Q).colLen 0
  rw [row_moment (n := n) (by unfold n; omega), row_moment (P := P) (n := n) (by unfold n; omega),
    row_moment (P := Q) (n := n) (by unfold n; omega), ← sum_add_distrib]
  simp only [addRows_row, mul_add]

def b (p : Weyl.Pair) := 2 * (moment p.1 + moment p.2) + p.2.card

@[simp] theorem b_join (p q : Weyl.Pair) : b (joinRows p q) = b p + b q := by
  simp only [b, joinRows, add_moment, addRows_card]
  omega

def single (h : ℕ) := diagram [h] (by rw [List.sortedGE_iff_pairwise]; simp)

@[simp] theorem single_row (h i : ℕ) : (single h).rowLen i = if i < h then 1 else 0 := by
  rw [single, row_diagram]
  by_cases hi : i < h <;> simp [width, hi]

@[simp] theorem single_card (h : ℕ) : (single h).card = h := by
  rw [single, card_diagram]
  simp

@[simp] theorem single_moment (h : ℕ) : moment (single h) = stair h := by
  have he : (single h).colLen 0 = h := by
    apply eq_of_forall_lt_iff
    intro i
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, single_row]
    split <;> omega
  rw [row_moment he.le]
  exact sum_congr rfl fun i hi ↦ by rw [single_row, ite_eq_left (mem_range.mp hi), mul_one]

/-- A vertical strip contributes at least the staircase moment. Equality
forces its occupied rows to be the first h rows. -/
theorem vertical_minimum (hv : Pieri.Vertical P Q) (hc : P.card + h = Q.card) :
    moment P + stair h ≤ moment Q ∧
      (moment Q ≤ moment P + stair h → Q = addRows P (single h)) := by
  let n := P.colLen 0 + Q.colLen 0
  let s := (range n).filter (fun i ↦ P.rowLen i < Q.rowLen i)
  have hp : P.colLen 0 ≤ n := Nat.le_add_right _ _
  have hq : Q.colLen 0 ≤ n := Nat.le_add_left _ _
  have he (i : ℕ) : Q.rowLen i = P.rowLen i + if i ∈ s then 1 else 0 := by
    have hi := hv i
    have hl : P.rowLen i < Q.rowLen i → i < n := fun hlt ↦
      (YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (show 0 < Q.rowLen i by omega))).trans_le hq
    simp only [s, mem_filter, mem_range]
    split <;> omega
  have hs : s ⊆ range n := filter_subset _ _
  have hcard : s.card = h := by
    rw [Pieri.row_sum hp, Pieri.row_sum hq] at hc
    simp only [he, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs,
      sum_const, smul_eq_mul, mul_one] at hc
    omega
  have hm : moment Q = moment P + ∑ i ∈ s, i := by
    rw [row_moment hq, row_moment hp]
    simp only [he, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib,
      ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
  obtain ⟨hl,hu⟩ := minimum_indices s hcard
  rw [hm]
  refine ⟨Nat.add_le_add_left hl _, fun hh ↦ Pieri.rows_ext fun i ↦ ?_⟩
  simp only [he, hu (by omega), mem_range, addRows_row, single_row]

theorem prior_minimum (hP : P ∈ Source.prior true h Q) :
    moment P + stair h ≤ moment Q ∧
      (moment Q ≤ moment P + stair h → Q = addRows P (single h)) := by
  rw [Source.mem_prior] at hP
  exact vertical_minimum hP.2 hP.1

theorem prior_top (P : YoungDiagram) (h : ℕ) :
    P ∈ Source.prior true h (addRows P (single h)) := by
  rw [Source.mem_prior, addRows_card, single_card, Source.fits, ite_eq_left rfl]
  refine ⟨rfl, fun i ↦ ?_⟩
  rw [addRows_row, single_row]
  split <;> omega

theorem cancel_rows (e : addRows P R = addRows Q R) : P = Q := by
  apply Pieri.rows_ext
  intro i
  have := congrArg (fun X ↦ YoungDiagram.rowLen X i) e
  simp only [addRows_row, Nat.add_right_cancel_iff] at this
  exact this

end BMSZ.Counting.JInduction
