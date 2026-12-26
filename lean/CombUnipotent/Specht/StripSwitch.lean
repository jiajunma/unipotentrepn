import CombUnipotent.Specht.YoungLevels

/-! # The local rule exchanging a strip addition and a strip removal -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

/-- For fixed side diagrams P, Q, each row length is reflected in
the interval between the larger next row and the smaller current row. -/
def reflectRow (P Q : YoungDiagram) (i r : ℕ) :=
  min (P.rowLen i) (Q.rowLen i) + max (P.rowLen (i+1)) (Q.rowLen (i+1)) - r

def gap (P Q R : YoungDiagram) := R.rowLen 0 - max (P.rowLen 0) (Q.rowLen 0)

structure Square (P Q R S : YoungDiagram) (k : ℕ) : Prop where
  leftUp : Horizontal P R
  rightUp : Horizontal Q R
  leftDown : Horizontal S P
  rightDown : Horizontal S Q
  top : R.rowLen 0 = max (P.rowLen 0) (Q.rowLen 0) + k
  rows : ∀ i, R.rowLen (i+1) + S.rowLen i =
    min (P.rowLen i) (Q.rowLen i) + max (P.rowLen (i+1)) (Q.rowLen (i+1))

def lowered (P Q R : YoungDiagram) (h : Horizontal P R) (g : Horizontal Q R) : YoungDiagram :=
  drawRows (fun i ↦ reflectRow P Q i (R.rowLen (i+1))) (by
    apply antitone_nat_of_succ_le
    intro i
    have h₀ := horizontal_rows.mp h i
    have h₁ := horizontal_rows.mp h (i+1)
    have g₀ := horizontal_rows.mp g i
    have g₁ := horizontal_rows.mp g (i+1)
    have h₂ := horizontal_rows.mp h (i+1+1)
    have g₂ := horizontal_rows.mp g (i+1+1)
    unfold reflectRow
    omega) (P.colLen 0)

theorem lowered_row (h : Horizontal P R) (g : Horizontal Q R) (i : ℕ) :
    (lowered P Q R h g).rowLen i = reflectRow P Q i (R.rowLen (i+1)) := by
  apply drawRows_row
  intro j hj
  have hz := TypeA.row_zero (μ := P) hj
  have h₁ := horizontal_rows.mp h (j+1)
  have g₁ := horizontal_rows.mp g (j+1)
  simp only [reflectRow]
  omega

theorem lower_square (h : Horizontal P R) (g : Horizontal Q R) :
    Square P Q R (lowered P Q R h g) (gap P Q R) := by
  refine ⟨h,g,horizontal_rows.mpr ?_,horizontal_rows.mpr ?_,?_,?_⟩
  · intro i
    rw [lowered_row,reflectRow]
    have := horizontal_rows.mp h i
    have := horizontal_rows.mp g i
    have := horizontal_rows.mp h (i+1)
    have := horizontal_rows.mp g (i+1)
    omega
  · intro i
    rw [lowered_row,reflectRow]
    have := horizontal_rows.mp h i
    have := horizontal_rows.mp g i
    have := horizontal_rows.mp h (i+1)
    have := horizontal_rows.mp g (i+1)
    omega
  · unfold gap
    have := horizontal_rows.mp h 0
    have := horizontal_rows.mp g 0
    omega
  · intro i
    rw [lowered_row,reflectRow]
    have := horizontal_rows.mp h i
    have := horizontal_rows.mp g i
    omega

def raisedRows (P Q S : YoungDiagram) (k : ℕ) : ℕ → ℕ
  | 0 => max (P.rowLen 0) (Q.rowLen 0) + k
  | i+1 => reflectRow P Q i (S.rowLen i)

theorem raised_interlaces (h : Horizontal S P) (g : Horizontal S Q) (k i : ℕ) :
    raisedRows P Q S k (i+1) ≤ min (P.rowLen i) (Q.rowLen i) ∧
    max (P.rowLen i) (Q.rowLen i) ≤ raisedRows P Q S k i := by
  have := horizontal_rows.mp h i
  have := horizontal_rows.mp g i
  cases i with
  | zero => simp only [raisedRows,reflectRow]; omega
  | succ i =>
    have := horizontal_rows.mp h i
    have := horizontal_rows.mp g i
    simp only [raisedRows,reflectRow]
    omega

def raised (P Q S : YoungDiagram) (h : Horizontal S P) (g : Horizontal S Q) (k : ℕ) :
    YoungDiagram :=
  drawRows (raisedRows P Q S k) (by
    apply antitone_nat_of_succ_le
    intro i
    have := raised_interlaces h g k i
    omega) (P.colLen 0 + 1)

theorem raised_row (h : Horizontal S P) (g : Horizontal S Q) (k i : ℕ) :
    (raised P Q S h g k).rowLen i = raisedRows P Q S k i := by
  apply drawRows_row
  rintro (_|j) hj
  · omega
  have := raised_interlaces h g k j
  have hz := TypeA.row_zero (μ := P) (i := j) (by omega)
  omega

theorem raise_square (h : Horizontal S P) (g : Horizontal S Q) (k : ℕ) :
    Square P Q (raised P Q S h g k) S k := by
  refine ⟨horizontal_rows.mpr ?_,horizontal_rows.mpr ?_,h,g,raised_row h g k 0,?_⟩
  · intro i
    rw [raised_row,raised_row]
    have := raised_interlaces h g k i
    omega
  · intro i
    rw [raised_row,raised_row]
    have := raised_interlaces h g k i
    omega
  · intro i
    rw [raised_row,raisedRows,reflectRow]
    have := horizontal_rows.mp h i
    have := horizontal_rows.mp g i
    omega

namespace Square
variable {k : ℕ} (h : Square P Q R S k)
include h

theorem gap_eq : gap P Q R = k := by rw [gap,h.top,Nat.add_sub_cancel_left]

theorem lower_eq : lowered P Q R h.leftUp h.rightUp = S := by
  refine rows_ext fun i ↦ ?_
  rw [lowered_row,reflectRow]
  have := h.rows i
  omega

theorem raise_eq : raised P Q S h.leftDown h.rightDown k = R := by
  apply rows_ext
  rintro (_|i)
  · rw [raised_row,raisedRows,h.top]
  · rw [raised_row,raisedRows,reflectRow]
    have := h.rows i
    omega

theorem prefix_sum (n : ℕ) :
    (∑ i ∈ range (n+1), R.rowLen i) + (∑ i ∈ range n, S.rowLen i) =
      (∑ i ∈ range n, P.rowLen i) + (∑ i ∈ range n, Q.rowLen i) +
        max (P.rowLen n) (Q.rowLen n) + k := by
  induction n with
  | zero => simp [h.top]
  | succ n ih =>
    rw [sum_range_succ _ (n+1),sum_range_succ S.rowLen n,
      sum_range_succ P.rowLen n,sum_range_succ Q.rowLen n]
    have := h.rows n
    omega

theorem size : R.card + S.card = P.card + Q.card + k := by
  let n := P.colLen 0 + Q.colLen 0 + R.colLen 0 + S.colLen 0
  have hp : P.colLen 0 ≤ n := by unfold n; omega
  have hq : Q.colLen 0 ≤ n := by unfold n; omega
  have hr : R.colLen 0 ≤ n+1 := by unfold n; omega
  have hs : S.colLen 0 ≤ n := by unfold n; omega
  rw [row_sum hr,row_sum hs,row_sum hp,row_sum hq,h.prefix_sum,
    TypeA.row_zero hp,TypeA.row_zero hq]
  simp

end Square
end BMSZ.Counting.Pieri
