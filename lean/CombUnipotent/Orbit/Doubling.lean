import CombUnipotent.Orbit.Induction

/-!
# Good descent of the induced partition

Definition 10.1 and Lemma 10.3 for all six real families. The descent
is computed by the column operation of Lemma 4.4. Trailing zeros are
allowed and the final statement is equality of Young diagrams.
-/

namespace BMSZ.Orbit
open BMSZ.Analysis (Kind)
open DualPart (PairParity RegularDescent momentDescent addFirst)

variable {xs ys : DualPart} {s : Kind} {n d k : ℕ}

@[simp] theorem orthogonal_dual (s : Kind) :
    orthogonal s.dual = !orthogonal s := by cases s <;> rfl
@[simp] theorem oddFree_dual (s : Kind) : oddFree s.dual = !oddFree s := by cases s <;> rfl
@[simp] theorem quaternionic_dual (s : Kind) :
    quaternionic s.dual = quaternionic s := by cases s <;> rfl
@[simp] theorem dual_dual (s : Kind) : s.dual.dual = s := by cases s <;> rfl

/-- Definition 10.1. The variable n denotes the dimension of the smaller
member of the descent, measured on its defining complex space. -/
def Good (s : Kind) (xs : DualPart) (n : ℕ) : Prop :=
  RegularDescent xs n ∧
  if quaternionic s then n = xs.tail.sum
  else if orthogonal s then first xs > second xs
  else n - xs.tail.sum ≤ 1

def kappa (s : Kind) (N n : ℕ) :=
  if quaternionic s then N - n
  else if orthogonal s then N - n - 1
  else N + 1 - n

theorem Good.le (h : Good s xs n) : xs.tail.sum ≤ n := by
  rcases h.1 with h | ⟨h,_⟩ <;> omega

theorem Good.naive (h : Good s xs n)
    (ho : orthogonal s ∨ quaternionic s) : n = xs.tail.sum := by
  obtain ⟨h₁,h₂⟩ := h
  split at h₂
  · exact h₂
  rcases h₁ with h | ⟨_,he⟩
  · exact h
  change first xs = second xs at he
  rcases ho with ho | hq
  · rw [ite_eq_left ho] at h₂
    omega
  · contradiction

theorem Good.extra (h : Good s xs n) : n - xs.tail.sum ≤ 1 := by
  by_cases ho : orthogonal s ∨ quaternionic s
  · rw [h.naive ho]; omega
  simp only [not_or] at ho
  simpa only [ite_eq_right ho.2, ite_eq_right ho.1] using h.2

theorem Good.balanced (h : Good s xs n) (he : n ≠ xs.tail.sum) :
    first xs = second xs := (h.1.resolve_left he).2

@[simp] theorem first_addFirst (d : ℕ) (xs : DualPart) :
    first (addFirst d xs) = first xs + d := by
  cases xs <;> simp [addFirst]
  split <;> simp_all

@[simp] theorem tail_addFirst (d : ℕ) (xs : DualPart) :
    (addFirst d xs).tail = xs.tail := by
  cases xs <;> simp [addFirst]
  split <;> rfl

theorem addFirst_sorted (h : xs.SortedGE) (d : ℕ) : (addFirst d xs).SortedGE := by
  cases xs with
  | nil => simp [addFirst]; split <;> simp [List.sortedGE_iff_pairwise]
  | cons x xs =>
    rw [DualPart.addFirst_cons, sorted_cons]
    exact ⟨(sorted_cons.mp h).1.trans (Nat.le_add_right _ _), (sorted_cons.mp h).2⟩

theorem pair_tail_tail (h : PairParity xs) : PairParity xs.tail.tail := by
  match xs with
  | [] | [_] => trivial
  | _ :: _ :: xs => exact h.2

theorem Good.descent_size (h : Good s xs n) : (momentDescent xs n).sum = n := by
  rw [momentDescent, DualPart.sum_addFirst, Nat.add_sub_of_le h.le]

theorem Good.descent (h : Good s xs n) (hp : Partition (orthogonal s) xs) :
    Partition (orthogonal s.dual) (momentDescent xs n) := by
  refine ⟨addFirst_sorted hp.sorted.pairwise.tail.sortedGE _, ?_⟩
  have hh := hp.parity
  rw [orthogonal_dual]
  by_cases ho : orthogonal s
  · rw [ho] at hh ⊢
    rw [momentDescent, h.naive (Or.inl ho), Nat.sub_self, DualPart.addFirst_zero]
    exact hh
  · simp only [Parity, ho, Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
      momentDescent, tail_addFirst] at hh ⊢
    exact pair_tail_tail hh

theorem head_pos (h : xs.SortedGE) (hn : 0 < xs.sum) : 0 < first xs := by
  induction xs with
  | nil => simp at hn
  | cons x xs ih =>
    rw [first_cons]
    obtain ⟨hle,ht⟩ := sorted_cons.mp h
    by_cases he : 0 < xs.sum
    · exact (ih ht he).trans_le hle
    · rw [List.sum_cons] at hn
      omega

theorem strict_head_two (h : xs.SortedGE) (hn : 2 ≤ xs.sum)
    (hs : second xs < first xs) : 2 ≤ first xs := by
  by_cases he : 0 < xs.tail.sum
  · have hh := head_pos h.pairwise.tail.sortedGE he
    rw [first_tail] at hh
    omega
  · rw [sum_split xs] at hn
    omega

theorem Good.ortho (h : Good s xs n) (hq : ¬quaternionic s) (ho : orthogonal s) :
    second xs < first xs := by
  simpa only [ite_eq_right hq, ite_eq_left ho] using h.2

theorem Good.kappa_eq (h : Good s xs n) :
    kappa s xs.sum n = if quaternionic s then first xs
      else if orthogonal s then first xs - 1 else first xs + 1 - (n - xs.tail.sum) := by
  have := h.le
  rw [kappa, sum_split xs]
  split
  · rename_i hq
    rw [h.naive (Or.inr hq)]
    omega
  split
  · rename_i ho
    rw [h.naive (Or.inl ho)]
    omega
  · omega

theorem Good.kappa_pos (h : Good s xs n) (hs : xs.SortedGE) (hn : 2 ≤ xs.sum) :
    0 < kappa s xs.sum n := by
  have hp := head_pos hs (by omega)
  have hx := h.extra
  rw [h.kappa_eq]
  split
  · exact hp
  rename_i hq
  split
  · rename_i ho
    have := strict_head_two hs hn (h.ortho hq ho)
    omega
  · omega

/-- Hypothesis (9.34) for the application in §10. -/
theorem Good.kappa_ge (h : Good s xs n) (hs : xs.SortedGE) :
    second (momentDescent xs n) ≤ kappa s xs.sum n := by
  have h₁ := second_le_first hs
  have h₂ := second_le_first hs.pairwise.tail.sortedGE
  have hx := h.extra
  rw [← first_tail, momentDescent, tail_addFirst, first_tail, h.kappa_eq]
  rw [first_tail] at h₂
  split
  · omega
  rename_i hq
  split
  · rename_i ho
    have := h.ortho hq ho
    omega
  · omega

/-- The same κ as the real parameter used in the convergence estimate. -/
theorem Good.kappa_real (h : Good s xs n) (hs : xs.SortedGE) (hn : 2 ≤ xs.sum) :
    (kappa s xs.sum n : ℝ) = s.p₀ xs.sum n := by
  have hk := h.kappa_pos hs hn
  cases s <;> simp only [Kind.p₀, kappa, quaternionic, orthogonal, Bool.false_eq_true,
    ite_true, ite_false] at hk ⊢ <;>
    repeat' rw [Nat.cast_sub (by omega)]
  all_goals push_cast; ring

theorem kappa_even (hq : quaternionic s)
    (he : xs.sum % 2 = 0) (he' : n % 2 = 0) : kappa s xs.sum n % 2 = 0 := by
  rw [kappa, ite_eq_left hq]
  omega

/-- The actual input to the second descent. -/
def doubledOrbit (s : Kind) (xs : DualPart) (n : ℕ) :=
  induceComplex s.dual (kappa s xs.sum n) (momentDescent xs n)

/-- The first three columns, with the convention of zero padding. -/
def doubleHead (s : Kind) (x y d : ℕ) : Triple :=
  if quaternionic s then ⟨x, x, y⟩
  else if orthogonal s then ⟨x-1, x-1, y⟩
  else ⟨x+2-d, x, y⟩

theorem Good.doubleHead_eq (h : Good s xs n) (hp : Partition (orthogonal s) xs) :
    collapsed (orthogonal s.dual) (kappa s xs.sum n) (first (momentDescent xs n)) =
      doubleHead s (first xs) (second xs) (n - xs.tail.sum) := by
  rw [orthogonal_dual, h.kappa_eq, momentDescent, first_addFirst, first_tail]
  have hle := second_le_first hp.sorted
  by_cases hq : quaternionic s
  · rw [h.naive (Or.inr hq), Nat.sub_self, Nat.add_zero]
    simp only [doubleHead, ite_eq_left hq, collapsed, Nat.add_zero, ite_eq_left hle]
    cases ho : orthogonal s
    · have hpar := hp.parity
      rw [ho] at hpar
      have := first_pair hpar
      simp [show (first xs - second xs) % 2 = 0 by omega]
    · rfl
  by_cases ho : orthogonal s
  · have hx := h.ortho hq ho
    rw [h.naive (Or.inl ho), Nat.sub_self, Nat.add_zero]
    simp [hq, ho, doubleHead, collapsed, show second xs ≤ first xs - 1 by omega]
  have hpar := hp.parity
  simp only [Parity, ite_eq_right ho] at hpar
  have := first_pair hpar
  have hd := h.extra
  by_cases he : n = xs.tail.sum
  · rw [he, Nat.sub_self]
    simp [doubleHead, hq, ho, collapsed, show second xs ≤ first xs + 1 by omega,
      show (first xs + 1 - second xs) % 2 = 1 by omega]
  · have hn := h.le
    rw [show n - xs.tail.sum = 1 by omega, h.balanced he]
    simp [doubleHead, hq, ho, collapsed]

theorem Good.doubled_formula (h : Good s xs n) (hp : Partition (orthogonal s) xs) :
    doubledOrbit s xs n =
      (doubleHead s (first xs) (second xs) (n - xs.tail.sum)).cols xs.tail := by
  unfold doubledOrbit induceComplex induce Triple.cols
  rw [h.doubleHead_eq hp, momentDescent, tail_addFirst]

theorem Good.induced (h : Good s xs n) (hp : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) :
    IsCollapse (orthogonal s.dual)
      (beforeCollapse (kappa s xs.sum n) (momentDescent xs n)) (doubledOrbit s xs n) :=
  induce_isCollapse (h.descent hp) (h.kappa_pos hp.sorted hn) (h.kappa_ge hp.sorted)

theorem Good.doubled_size (h : Good s xs n) (hp : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) :
    (doubledOrbit s xs n).sum = n + 2 * kappa s xs.sum n := by
  rw [(h.induced hp hn).size, inserted_size, h.descent_size]

theorem sum_second (xs : DualPart) :
    xs.sum = first xs + (second xs + xs.tail.tail.sum) := by
  rw [sum_split xs, sum_split xs.tail, first_tail]

theorem Good.doubled_good (h : Good s xs n) (hp : Partition (orthogonal s) xs) :
    Good s.dual (doubledOrbit s xs n) xs.sum := by
  rw [h.doubled_formula hp]
  have hs := sum_second xs
  have hd := h.extra
  have hstrict : ¬quaternionic s → orthogonal s → second xs < first xs :=
    fun hq ho ↦ h.ortho hq ho
  simp only [Good, RegularDescent, quaternionic_dual, orthogonal_dual, doubleHead, Triple.cols,
    List.tail_cons, List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, first_cons, second_cons]
  cases hq : quaternionic s <;> cases ho : orthogonal s <;>
    simp [hq, ho] at hstrict ⊢ <;> omega

/-- The second descent recovers the two leading columns even when one is
zero. The remaining columns were carried unchanged. -/
theorem Good.doubled_descent (h : Good s xs n) (hp : Partition (orthogonal s) xs) :
    momentDescent (doubledOrbit s xs n) xs.sum = first xs :: second xs :: xs.tail.tail := by
  rw [h.doubled_formula hp]
  have hs := sum_second xs
  have hstrict : ¬quaternionic s → orthogonal s → second xs < first xs :=
    fun hq ho ↦ h.ortho hq ho
  simp only [momentDescent, doubleHead, Triple.cols, List.tail_cons, List.sum_cons,
    DualPart.addFirst_cons, List.cons.injEq, and_true]
  cases hq : quaternionic s <;> cases ho : orthogonal s <;>
    simp [hq, ho] at hstrict ⊢ <;> omega

theorem getD_pad (xs : DualPart) (i : ℕ) :
    (first xs :: second xs :: xs.tail.tail).getD i 0 = xs.getD i 0 := by
  match i with
  | 0 | 1 => rfl
  | i + 2 =>
    match xs with
    | [] | [_] | _ :: _ :: _ => rfl

/-- Lemma 10.3, including the size and dominance characterization
of the induced orbit used in its statement. -/
theorem lemma_10_3 (h : Good s xs n) (hp : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) :
    let z := doubledOrbit s xs n
    let y := momentDescent z xs.sum
    IsCollapse (orthogonal s.dual) (beforeCollapse (kappa s xs.sum n) (momentDescent xs n)) z ∧
    Good s.dual z xs.sum ∧
    ∃ hy : Partition (orthogonal s) y, diagram y hy.sorted = diagram xs hp.sorted := by
  have hg := h.doubled_good hp
  have hc := h.induced hp hn
  have hh := hg.descent hc.valid
  rw [dual_dual] at hh
  refine ⟨hc, hg, hh, diagram_eq _ _ ?_⟩
  intro i
  rw [h.doubled_descent hp, getD_pad]

/-- One can see the distinction inside the hypotheses of Lemma 10.3.
D* with columns (2,1,1) descends to C* with columns (1,1). Both complex
Lie algebras exist, although the latter orbit has no C* signed diagram. -/
theorem doubling_example :
    let xs := [2,1,1]
    let ys := momentDescent xs 2
    let z := doubledOrbit .Dstar xs 2
    let old := induce (oddFree .Cstar) 2 ys
    Partition (orthogonal .Dstar) xs ∧ Good .Dstar xs 2 ∧
    kappa .Dstar xs.sum 2 = 2 ∧ ys = [1,1] ∧ z = [2,2,1,1] ∧
    Good .Cstar z 4 ∧ momentDescent z 4 = xs ∧ ¬ Good .Cstar old 4 := by
  have hp : Partition (orthogonal .Dstar) [2,1,1] :=
    ⟨by simp [List.sortedGE_iff_pairwise], by simp [orthogonal, Parity, PairParity]⟩
  have hg : Good .Dstar [2,1,1] 2 := ⟨Or.inl rfl, rfl⟩
  refine ⟨hp, hg, rfl, rfl, rfl, hg.doubled_good hp, rfl, fun h ↦ ?_⟩
  exact absurd (show 4 = 3 from h.2) (by decide)

end BMSZ.Orbit
