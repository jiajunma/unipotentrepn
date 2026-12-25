import CombUnipotent.Orbit.Rank

/-!
# Parity collapse for arbitrary partitions

Write r j for the rank of the j-th power, so successive differences
are column heights. Ranks are discretely convex. In an orthogonal
partition every odd power has even rank, and in a symplectic partition
every even power does. The greatest possible ranks after collapse
are obtained by rounding those entries down to even numbers, then
taking the convexity bound at each intervening positive index.
-/

namespace BMSZ.Orbit
open DualPart (PairParity)

variable {xs ys : DualPart} {o : Bool} {j l : ℕ} {f g : ℕ → ℕ}

def ranks (xs : DualPart) (j : ℕ) := (xs.drop j).sum

@[simp] theorem ranks_zero (xs : DualPart) : ranks xs 0 = xs.sum := rfl
@[simp] theorem ranks_nil (j : ℕ) : ranks [] j = 0 := by simp [ranks]
@[simp] theorem ranks_cons (x : ℕ) (xs : DualPart) (j : ℕ) :
    ranks (x :: xs) (j+1) = ranks xs j := rfl

theorem ranks_step (xs : DualPart) (j : ℕ) :
    ranks xs j = xs.getD j 0 + ranks xs (j+1) := drop_step _ _

theorem ranks_end (h : xs.length ≤ j) : ranks xs j = 0 := by
  simp [ranks,List.drop_eq_nil_of_le h]

theorem ranks_decreasing (xs : DualPart) (j : ℕ) : ranks xs (j+1) ≤ ranks xs j := by
  rw [ranks_step xs j]
  exact Nat.le_add_left _ _

def ConvexRanks (f : ℕ → ℕ) : Prop := ∀ j, 2 * f (j+1) ≤ f j + f (j+2)

def EvenRanks (o : Bool) (f : ℕ → ℕ) : Prop := ∀ j, j % 2 = o.toNat → f j % 2 = 0

theorem sorted_iff_convex : xs.SortedGE ↔ ConvexRanks (ranks xs) := by
  induction xs with
  | nil => simp [ConvexRanks,List.sortedGE_iff_pairwise]
  | cons x xs ih =>
    rw [sorted_cons, ih]
    have he : ranks xs 0 = first xs + ranks xs 1 := ranks_step _ _
    have h₀ : ranks (x :: xs) 0 = x + ranks xs 0 := rfl
    constructor
    · rintro ⟨hx,hs⟩ (_|i)
      · rw [h₀,ranks_cons,ranks_cons]
        omega
      · exact hs i
    · intro h
      have ha := h 0
      change 2 * ranks xs 0 ≤ ranks (x :: xs) 0 + ranks xs 1 at ha
      exact ⟨by omega,fun j ↦ h (j+1)⟩

theorem pair_iff_even (xs : DualPart) : PairParity xs ↔ EvenRanks false (ranks xs) := by
  match xs with
  | [] => simp [PairParity,EvenRanks]
  | [x] =>
    constructor
    · rintro hx (_|i)
      · simpa using (show x % 2 = 0 from hx)
      · simp
    · intro h
      simpa [PairParity] using h 0 rfl
  | x :: y :: xs =>
    rw [PairParity,pair_iff_even xs]
    constructor
    · rintro ⟨he,ht⟩ (_|_|i) hi
      · have := ht 0 rfl
        simp only [ranks_zero,List.sum_cons] at this ⊢
        omega
      · contradiction
      · exact ht i (by omega)
    · intro h
      have ha := h 0 rfl
      have hb := h 2 rfl
      simp only [ranks_cons,ranks_zero,List.sum_cons] at ha hb
      exact ⟨by omega,fun i hi ↦ h (i+2) (by omega)⟩

theorem parity_iff_even : Parity o xs ↔ EvenRanks o (ranks xs) := by
  cases o with
  | false => exact pair_iff_even xs
  | true =>
    change PairParity xs.tail ↔ _
    rw [pair_iff_even]
    cases xs with
    | nil => simp [EvenRanks]
    | cons x xs =>
      constructor
      · rintro h (_|i) hi
        · contradiction
        · exact h i (by simp at hi ⊢; omega)
      · intro h j hj
        exact h (j+1) (by simp at hj ⊢; omega)

theorem Partition.convex (h : Partition o xs) : ConvexRanks (ranks xs) :=
  sorted_iff_convex.mp h.sorted

theorem Partition.even (h : Partition o xs) : EvenRanks o (ranks xs) :=
  parity_iff_even.mp h.parity

/-- Only entries of the prescribed parity are rounded at this stage. -/
def roundEven (t : ℕ) := t - t % 2

def repaired (o : Bool) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j % 2 = o.toNat then roundEven (f j)
  else if j = 0 then f j
  else min (f j) ((roundEven (f (j-1)) + roundEven (f (j+1))) / 2)

theorem repaired_even (o : Bool) (f : ℕ → ℕ) : EvenRanks o (repaired o f) := by
  intro j hj
  rw [repaired,ite_eq_left hj, roundEven]
  omega

theorem repaired_le (o : Bool) (f : ℕ → ℕ) (j : ℕ) : repaired o f j ≤ f j := by
  unfold repaired roundEven
  split_ifs <;> omega

theorem repaired_zero (h : o = false → f 0 % 2 = 0) : repaired o f 0 = f 0 := by
  cases o <;> simp [repaired,roundEven] at h ⊢
  omega

theorem repaired_forced (h : j % 2 = o.toNat) :
    repaired o f j = f j - f j % 2 := by rw [repaired,ite_eq_left h]; rfl

/-- Loss at an intervening entry is forced exactly at a straight
segment with both endpoints odd. -/
theorem repaired_between (hc : ConvexRanks f) (hj : (j+1) % 2 ≠ o.toNat) :
    repaired o f (j+1) =
      if f j + f (j+2) = 2 * f (j+1) ∧ f j % 2 = 1 ∧ f (j+2) % 2 = 1 then
        f (j+1) - 1 else f (j+1) := by
  have := hc j
  simp only [repaired,ite_eq_right hj,Nat.succ_ne_zero,ite_false,
    Nat.add_sub_cancel,roundEven]
  rw [show j+1+1 = j+2 from rfl]
  split_ifs <;> omega

theorem repaired_close (hc : ConvexRanks f) (o : Bool) (j : ℕ) :
    f j ≤ repaired o f j + 1 := by
  cases j with
  | zero => simp only [repaired,roundEven,ite_true]; split <;> omega
  | succ i =>
    by_cases h : (i+1)%2 = o.toNat
    · rw [repaired_forced h]
      omega
    · rw [repaired_between hc h]
      split <;> omega

theorem repaired_convex (hc : ConvexRanks f) (o : Bool) :
    ConvexRanks (repaired o f) := by
  intro j
  have h := hc j
  have ho : o.toNat ≤ 1 := by cases o <;> decide
  by_cases hj : (j+1) % 2 = o.toNat
  · rw [repaired_forced hj]
    by_cases he : f (j+1) % 2 = 1
    · have := repaired_close hc o j
      have := repaired_close hc o (j+2)
      omega
    have hr := repaired_between (j := j+1) (o := o) hc (by omega)
    rw [ite_eq_right (by simp [he])] at hr
    rw [show j+1+1 = j+2 from rfl] at hr
    rw [hr]
    cases j with
    | zero =>
      have hn : 0 % 2 ≠ o.toNat := by omega
      simp only [repaired,ite_eq_right hn,ite_true]
      omega
    | succ i =>
      rw [repaired_between (o := o) hc (by omega)]
      rw [show i+1+1 = i+2 from rfl] at he
      split <;> omega
  · have he : j % 2 = o.toNat := by omega
    have hf : (j+2) % 2 = o.toNat := by omega
    rw [repaired_forced he,repaired_forced hf, repaired_between hc hj]
    split <;> omega

/-- Maximality against every convex rank sequence satisfying the parity
constraint. The upper bound need not itself have finite support. -/
theorem le_repaired (hc : ConvexRanks g) (he : EvenRanks o g) (hb : ∀ j, g j ≤ f j)
    (j : ℕ) : g j ≤ repaired o f j := by
  have ho : o.toNat ≤ 1 := by cases o <;> decide
  have := hb j
  by_cases hj : j % 2 = o.toNat
  · have := he j hj
    rw [repaired_forced hj]
    omega
  cases j with
  | zero => simpa only [repaired,ite_eq_right hj,ite_true] using hb 0
  | succ j =>
    have := hc j
    have := hb j
    have := hb (j+2)
    have := he j (by omega)
    have := he (j+2) (by omega)
    simp only [repaired,ite_eq_right hj, Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel, roundEven]
    rw [show j+1+1 = j+2 from rfl]
    omega

theorem ConvexRanks.decrease (h : ConvexRanks f) (hz : ∀ j, l ≤ j → f j = 0)
    (i : ℕ) : f (i+1) ≤ f i := by
  by_cases hi : i ≤ l
  · induction hi using Nat.decreasingInduction with
    | self => rw [hz _ (by omega)]; exact Nat.zero_le _
    | of_succ i _ ih =>
      have := h i
      rw [show i+1+1 = i+2 from rfl] at ih
      omega
  · rw [hz _ (by omega)]; exact Nat.zero_le _

def fromRanks (f : ℕ → ℕ) (l : ℕ) : DualPart :=
  (List.range l).map fun j ↦ f j - f (j+1)

theorem fromRanks_get (hz : ∀ j, l ≤ j → f j = 0) (i : ℕ) :
    (fromRanks f l).getD i 0 = f i - f (i+1) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < l
  · rw [List.getElem?_eq_getElem (by simp [fromRanks,hi])]
    simp [fromRanks]
  · rw [List.getElem?_eq_none (by simp [fromRanks]; omega), hz _ (by omega)]
    simp

theorem fromRanks_spec (h : ConvexRanks f) (hz : ∀ j, l ≤ j → f j = 0) :
    ranks (fromRanks f l) = f := by
  funext i
  by_cases hi : i ≤ l
  · induction hi using Nat.decreasingInduction with
    | self => rw [hz l le_rfl,ranks_end (by simp [fromRanks])]
    | of_succ i _ ih =>
      rw [ranks_step, fromRanks_get hz, ih, Nat.sub_add_cancel (h.decrease hz i)]
  · rw [hz _ (by omega),ranks_end (by simp [fromRanks]; omega)]

/-- A total algorithm. Orthogonal inputs may have either size. A
symplectic collapse requires even size. Empty columns are harmless. -/
def collapse (o : Bool) (xs : DualPart) : DualPart :=
  fromRanks (repaired o (ranks xs)) xs.length

theorem collapse_ranks (h : xs.SortedGE) (o : Bool) :
    ranks (collapse o xs) = repaired o (ranks xs) := by
  apply fromRanks_spec (repaired_convex (sorted_iff_convex.mp h) o)
  intro j hj
  exact Nat.eq_zero_of_le_zero ((repaired_le o _ j).trans_eq (ranks_end hj))

theorem collapse_partition (h : xs.SortedGE) (o : Bool) : Partition o (collapse o xs) := by
  refine ⟨sorted_iff_convex.mpr ?_,parity_iff_even.mpr ?_⟩ <;> rw [collapse_ranks h]
  · exact repaired_convex (sorted_iff_convex.mp h) o
  · exact repaired_even _ _

theorem collapse_size (h : xs.SortedGE) (hp : o = false → xs.sum % 2 = 0) :
    (collapse o xs).sum = xs.sum := by
  change ranks (collapse o xs) 0 = _
  rw [collapse_ranks h, repaired_zero hp]
  rfl

/-- The algorithm computes the greatest classical diagram dominated
by the input, for an arbitrary number of columns. -/
theorem collapse_spec (h : xs.SortedGE) (hp : o = false → xs.sum % 2 = 0) :
    IsCollapse o xs (collapse o xs) := by
  have hs := collapse_size h hp
  refine ⟨collapse_partition h o,hs,?_,?_⟩
  · apply (dominates_iff_ranks hs.symm).mpr
    change ∀ i, ranks (collapse o xs) i ≤ ranks xs i
    rw [collapse_ranks h]
    exact repaired_le _ _
  · intro ys hy hsize hle
    apply (dominates_iff_ranks (hs.trans hsize.symm)).mpr
    change ∀ i, ranks ys i ≤ ranks (collapse o xs) i
    rw [collapse_ranks h]
    exact le_repaired hy.convex hy.even ((dominates_iff_ranks hsize.symm).mp hle)

theorem collapse_fixed (h : Partition o xs) : collapse o xs = xs := by
  have hn : o = false → xs.sum % 2 = 0 := by
    rintro rfl
    exact h.even 0 rfl
  have hc := collapse_spec h.sorted hn
  have hi : IsCollapse o xs xs := ⟨h,rfl,fun _ ↦ le_rfl,fun _ _ _ hd ↦ hd⟩
  apply List.ext_getElem
  · simp [collapse,fromRanks]
  · intro i ha hb
    simpa [List.getD,ha,hb] using hc.unique hi i

end BMSZ.Orbit
