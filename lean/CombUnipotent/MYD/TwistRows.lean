import CombUnipotent.CountingProof.OrthogonalLists

/-!
# Rows of length three modulo four in the Barbasch–Vogan diagram

For type B, the difference of columns 4j+3 and 4j+4 detects whether
the four dual rows numbered 4j+2 through 4j+5 are all equal.
All lists are extended by zeros.
-/

namespace DualPart

/-- There is no row of length congruent to three modulo four.
The argument is the sequence of column heights. -/
def NoThirdRows (cs : DualPart) : Prop :=
  ∀ i : ℕ, (i + 1) % 4 = 3 → cs.getD i 0 - cs.getD (i + 1) 0 = 0

theorem noThirdRows_iff (cs : DualPart) :
    NoThirdRows cs ↔ ∀ j : ℕ, cs.getD (4*j+2) 0 - cs.getD (4*j+3) 0 = 0 := by
  constructor
  · exact fun h j ↦ h (4*j+2) (by omega)
  · intro h i hi
    have he : i = 4*(i/4)+2 := by omega
    conv_lhs => rw [he]
    exact h (i/4)

variable {dp : DualPart}

private theorem pair_boundary (h : OrbitInput dp .M) (j : ℕ) :
    (bvPairs dp).getD (4*j+1) 0 - (bvPairs dp).getD (4*j+2) 0 = 0 ↔
      dp.getD (4*j) 0 = dp.getD (4*j+3) 0 := by
  induction j generalizing dp with
  | zero =>
    match dp with
    | [] => simp [bvPairs]
    | [a] =>
      have ha : a%2 = 0 := h.head_mod
      simp [bvPairs, ha, h.head_pos.ne']
    | [a,b] =>
      have ha := h.head_pos
      have hb := h.tail.head_pos
      rw [bvPairs]
      split <;> simp [bvPairs] <;> omega
    | [a,b,c] =>
      have ha := h.head_pos
      have hb := h.tail.head_ge
      have hc := h.tail.tail.head_pos
      have he : c%2 = 0 := h.tail.tail.head_mod
      rw [bvPairs]
      split <;> simp [bvPairs, he] <;> omega
    | a :: b :: c :: d :: l =>
      have ha := h.head_ge
      have hb := h.tail.head_ge
      have hc := h.tail.tail.head_ge
      have hd := h.tail.tail.tail.head_pos
      simp only [bvPairs]
      split_ifs <;> simp <;> omega
  | succ j ih =>
    rw [Nat.mul_succ]
    match dp with
    | [] => simp [bvPairs]
    | [_] | [_,_] | [_,_,_] =>
      simp only [bvPairs]
      split_ifs <;> simp
    | a :: b :: c :: d :: l =>
      have hh : OrbitInput l .M := h.tail.tail.tail.tail
      have hu := ih hh
      simp only [bvPairs]
      split_ifs <;> simpa only [List.getD_cons_succ] using hu

private theorem even_tail (h : OrbitInput dp (bdLabel true)) : OrbitInput dp.tail .M := by
  cases dp with
  | nil => exact h.descent
  | cons _ _ => exact h.tail

/-- Pointwise row multiplicity test. The right side compares one-based
row lengths of the original dual diagram, including padded zeros. -/
theorem bv_third_row_iff (h : OrbitInput dp (bdLabel true)) (j : ℕ) :
    (bvCols dp (bdLabel true)).getD (4*j+2) 0 -
      (bvCols dp (bdLabel true)).getD (4*j+3) 0 = 0 ↔
      row dp (4*j+2) = row dp (4*j+5) := by
  simp only [bdLabel, ↓reduceIte, bvCols, List.getD_cons_succ, row, h.regular]
  rw [pair_boundary (even_tail h)]
  cases dp <;> simp

theorem noThirdRows_bv_iff_rows (h : OrbitInput dp (bdLabel true)) :
    NoThirdRows (bvCols dp (bdLabel true)) ↔
      ∀ j : ℕ, row dp (4*j+2) = row dp (4*j+5) := by
  rw [noThirdRows_iff]
  exact forall_congr' (bv_third_row_iff h)

private theorem blocks_of_ends {dp : DualPart} (h : OrbitInput dp .M)
    (he : ∀ j : ℕ, dp.getD (4*j) 0 = dp.getD (4*j+3) 0) :
    ∃ ys : DualPart, dp = ys.flatMap fun y ↦ [y,y,y,y] := by
  match dp with
  | [] => exact ⟨[], rfl⟩
  | [a] | [a,_] | [a,_,_] =>
    have ha := h.head_pos
    have ht := he 0
    simp at ht
    omega
  | a :: b :: c :: d :: l =>
    have ha := h.head_ge
    have hb := h.tail.head_ge
    have hc := h.tail.tail.head_ge
    have ht : a = d := he 0
    obtain ⟨ys,hys⟩ := blocks_of_ends (dp := l) h.tail.tail.tail.tail
      (fun j ↦ by simpa only [Nat.mul_succ, List.getD_cons_succ] using he (j+1))
    exact ⟨a :: ys, by simp [hys, show b = a by omega, show c = a by omega, ht]⟩

private theorem ends_of_blocks (ys : DualPart) (j : ℕ) :
    let l := ys.flatMap fun y ↦ [y,y,y,y]
    l.getD (4*j) 0 = l.getD (4*j+3) 0 := by
  induction j generalizing ys with
  | zero => cases ys <;> rfl
  | succ j ih =>
    cases ys with
    | nil => simp
    | cons a ys => simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.mul_succ, List.getD_cons_succ] using ih ys

/-- The row obstruction vanishes exactly when the rows after the first
can be grouped into consecutive blocks of four equal rows. -/
theorem noThirdRows_bv_iff (h : OrbitInput dp (bdLabel true)) :
    NoThirdRows (bvCols dp (bdLabel true)) ↔
      ∃ ys : DualPart, dp.tail = ys.flatMap fun y ↦ [y,y,y,y] := by
  rw [noThirdRows_iff]
  change (∀ j, (bvPairs dp.tail).getD (4*j+1) 0 -
    (bvPairs dp.tail).getD (4*j+2) 0 = 0) ↔ _
  simp only [pair_boundary (even_tail h)]
  constructor
  · exact blocks_of_ends (even_tail h)
  · rintro ⟨ys, he⟩ j
    rw [he]
    exact ends_of_blocks ys j

/-- Equivalent local criterion listing all three equalities in the block. -/
theorem bv_third_row_iff_block (h : OrbitInput dp (bdLabel true)) (j : ℕ) :
    (bvCols dp (bdLabel true)).getD (4*j+2) 0 -
      (bvCols dp (bdLabel true)).getD (4*j+3) 0 = 0 ↔
      row dp (4*j+2) = row dp (4*j+3) ∧ row dp (4*j+3) = row dp (4*j+4) ∧
      row dp (4*j+4) = row dp (4*j+5) := by
  rw [bv_third_row_iff h]
  have ha := row_le dp (show 4*j+2 ≤ 4*j+3 by omega)
  have hb := row_le dp (show 4*j+3 ≤ 4*j+4 by omega)
  have hc := row_le dp (show 4*j+4 ≤ 4*j+5 by omega)
  omega

theorem not_noThirdRows_bv_iff (h : OrbitInput dp (bdLabel true)) :
    ¬ NoThirdRows (bvCols dp (bdLabel true)) ↔
      ∃ j : ℕ, row dp (4*j+5) < row dp (4*j+2) := by
  rw [noThirdRows_bv_iff_rows h, not_forall]
  exact exists_congr fun j ↦ by
    have := row_le dp (show 4*j+2 ≤ 4*j+5 by omega)
    omega

end DualPart
