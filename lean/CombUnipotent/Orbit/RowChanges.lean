import CombUnipotent.Orbit.Collapse

/-!
# The plus and minus operations on partitions

In column coordinates, extending the first row appends a column of
height one after the positive columns. Shortening the last nonempty
row subtracts one from the last column of maximal height.
-/

namespace BMSZ.Orbit

variable {xs ys : DualPart} {i : ℕ}

def rowPlus : DualPart → DualPart
  | [] => [1]
  | x::xs => if x = 0 then [1] else x :: rowPlus xs

def rowMinus : DualPart → DualPart
  | [] => []
  | x::xs => if x ≤ first xs then x :: rowMinus xs else (x-1) :: xs

theorem ranks_tail (xs : DualPart) (i : ℕ) : ranks xs.tail i = ranks xs (i+1) := by
  cases xs <;> simp

theorem ranks_le_size (xs : DualPart) (i : ℕ) : ranks xs i ≤ xs.sum := by
  have := List.sum_take_add_sum_drop xs i
  unfold ranks
  omega

theorem sum_zero_of_first_zero (h : xs.SortedGE) (hh : first xs = 0) : xs.sum = 0 := by
  by_contra! hp
  have := head_pos h (Nat.pos_of_ne_zero hp)
  omega

theorem width_zero_of_first_zero (h : xs.SortedGE) (hh : first xs = 0) (i : ℕ) :
    width xs i = 0 := by
  have he : ¬0 < width xs i := fun ha ↦
    (not_lt_of_ge (Nat.zero_le _)) ((width_iff h _ 0).mp ha |>.trans_eq hh)
  omega

theorem rowPlus_sorted (h : xs.SortedGE) : (rowPlus xs).SortedGE := by
  induction xs with
  | nil => simp [rowPlus,List.sortedGE_iff_pairwise]
  | cons x xs ih =>
    rw [rowPlus]
    obtain ⟨hl,hs⟩ := sorted_cons.mp h
    split
    · simp [List.sortedGE_iff_pairwise]
    refine sorted_cons.mpr ⟨?_,ih hs⟩
    cases xs <;> simp [rowPlus] at hl ⊢
    · omega
    · split <;> simp <;> omega

theorem rowMinus_first (xs : DualPart) : first (rowMinus xs) ≤ first xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs => rw [rowMinus]; split <;> simp

theorem rowMinus_sorted (h : xs.SortedGE) : (rowMinus xs).SortedGE := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨hl,hs⟩ := sorted_cons.mp h
    rw [rowMinus]
    split
    · exact sorted_cons.mpr ⟨(rowMinus_first _).trans hl,ih hs⟩
    · exact sorted_cons.mpr ⟨by omega,hs⟩

theorem rowPlus_sum (h : xs.SortedGE) : (rowPlus xs).sum = xs.sum + 1 := by
  induction xs with
  | nil => simp [rowPlus]
  | cons x xs ih =>
    rw [rowPlus]
    split
    · rw [sum_zero_of_first_zero h (by assumption)]
      rfl
    · rw [List.sum_cons,List.sum_cons,ih h.pairwise.tail.sortedGE,Nat.add_assoc]

theorem rowMinus_sum (h : xs.SortedGE) (hn : 0 < xs.sum) :
    (rowMinus xs).sum + 1 = xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have hx : 0 < x := head_pos h hn
    rw [rowMinus]
    split
    · have hp : 0 < xs.sum := by rw [sum_split xs]; omega
      rw [List.sum_cons,List.sum_cons,Nat.add_assoc,ih h.pairwise.tail.sortedGE hp]
    · simp only [List.sum_cons]; omega

theorem rowPlus_width (h : xs.SortedGE) (i : ℕ) :
    width (rowPlus xs) i = width xs i + if i = 0 then 1 else 0 := by
  induction xs with
  | nil => simp [rowPlus]
  | cons x xs ih =>
    rw [rowPlus]
    split
    · rw [width_zero_of_first_zero h (by assumption)]
      simp [width]
    · rw [width_cons,width_cons,ih h.pairwise.tail.sortedGE]
      omega

theorem rowMinus_width (h : xs.SortedGE) (i : ℕ) :
    width (rowMinus xs) i + (if i+1 = first xs then 1 else 0) = width xs i := by
  induction xs with
  | nil => simp [rowMinus]
  | cons x xs ih =>
    obtain ⟨hl,hs⟩ := sorted_cons.mp h
    rw [rowMinus,first_cons]
    split
    · rw [width_cons,width_cons]
      have := ih hs
      split_ifs at * <;> omega
    · rw [width_cons,width_cons]
      split_ifs <;> omega

theorem rowPlus_ranks (h : xs.SortedGE) (i : ℕ) :
    ranks (rowPlus xs) i ≤ ranks xs i + 1 := by
  induction xs generalizing i with
  | nil => exact ranks_le_size [1] i |>.trans (by simp)
  | cons x xs ih =>
    cases i with
    | zero => exact (rowPlus_sum h).le
    | succ i =>
      rw [rowPlus]
      split
      · simp
      · exact ih h.pairwise.tail.sortedGE i

theorem rowMinus_ranks (h : xs.SortedGE) (hn : 0 < xs.sum) (i : ℕ) :
    ranks (rowMinus xs) i ≤ ranks xs i := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    have hx : 0 < x := head_pos h hn
    cases i with
    | zero => rw [ranks_zero,ranks_zero,← rowMinus_sum h hn]; omega
    | succ i =>
      rw [rowMinus]
      split
      · exact ih h.pairwise.tail.sortedGE (by rw [sum_split xs]; omega) i
      · exact le_rfl

theorem small_tail (h : ys.SortedGE) (hn : ys.sum ≤ 1) (i : ℕ) :
    ranks ys (i+1) = 0 := by
  have ht : ys.tail.sum = 0 := by
    by_contra! hp
    have := head_pos h.pairwise.tail.sortedGE (Nat.pos_of_ne_zero hp)
    rw [sum_split ys] at hn
    have hl := second_le_first h
    rw [← first_tail] at hl
    omega
  rw [← ranks_tail]
  exact Nat.eq_zero_of_le_zero ((ranks_le_size _ _).trans_eq ht)

/-- With a partition as the lower sequence, the uniform bound +1
automatically cuts off at the last new column. -/
theorem le_rowPlus (h : xs.SortedGE) (g : ys.SortedGE)
    (hb : ∀ j, ranks ys j ≤ ranks xs j + 1) (i : ℕ) :
    ranks ys i ≤ ranks (rowPlus xs) i := by
  induction xs generalizing ys i with
  | nil =>
    cases i with
    | zero => exact hb 0
    | succ i => rw [small_tail g (by simpa using hb 0)]; exact Nat.zero_le _
  | cons x xs ih =>
    cases i with
    | zero => rw [ranks_zero,ranks_zero,rowPlus_sum h]; exact hb 0
    | succ i =>
      rw [rowPlus]
      split
      · have ht := hb 0
        rw [ranks_zero,ranks_zero,sum_zero_of_first_zero h (by assumption)] at ht
        rw [small_tail g ht]
        exact Nat.zero_le _
      · rw [← ranks_tail ys,ranks_cons]
        exact ih h.pairwise.tail.sortedGE g.pairwise.tail.sortedGE
          (fun j ↦ by rw [ranks_tail]; exact hb (j+1)) i

/-- A strict inequality of the total sizes propagates through the
initial block of equal heights by discrete convexity. -/
theorem le_rowMinus (h : xs.SortedGE) (g : ys.SortedGE) (hn : ys.sum < xs.sum)
    (hb : ∀ j, ranks ys j ≤ ranks xs j) (i : ℕ) :
    ranks ys i ≤ ranks (rowMinus xs) i := by
  induction xs generalizing ys i with
  | nil => simp at hn
  | cons x xs ih =>
    cases i with
    | zero =>
      have := rowMinus_sum h (by omega)
      rw [ranks_zero,ranks_zero]; omega
    | succ i =>
      rw [rowMinus]
      split
      · have he := (sorted_cons.mp h).1
        have hc := sorted_iff_convex.mp g 0
        have ht := hb 2
        rw [← ranks_tail ys 0] at hc
        rw [ranks_cons,← ranks_tail xs 0] at ht
        change 2 * ys.tail.sum ≤ ys.sum + ranks ys 2 at hc
        change ranks ys 2 ≤ xs.tail.sum at ht
        rw [List.sum_cons] at hn
        have hs : ys.tail.sum < xs.sum := by
          rw [sum_split xs] at hn ⊢
          omega
        rw [← ranks_tail ys,ranks_cons]
        exact ih h.pairwise.tail.sortedGE g.pairwise.tail.sortedGE hs
          (fun j ↦ by rw [ranks_tail]; exact hb (j+1)) i
      · exact hb (i+1)

end BMSZ.Orbit
