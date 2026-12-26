import CombUnipotent.Orbit.SinglePair

/-! # Transitivity of collapse under successive pairs of equal columns -/

namespace BMSZ.Orbit.Levi

variable {xs bs ys : DualPart} {o : Bool} {i k : ℕ} {g : ℕ → ℕ}

theorem pair_raw_bounds (hs : xs.SortedGE) (k i : ℕ) :
    ranks (glRaw xs [k]) i ≤ ranks xs i + 2*k ∧ ranks (glRaw xs [k]) (i+2) ≤ ranks xs i := by
  have hm (n) : xs.getD n 0 ≤ (glRaw xs [k]).getD n 0 := by
    by_contra! h
    have ht := (width_iff hs _ _).mpr h
    have hu := (width_iff (glRaw_sorted xs [k]) ((glRaw xs [k]).getD n 0) n).not.mpr
      (lt_irrefl _)
    rw [glRaw_width] at hu
    omega
  have hn (n) : (glRaw xs [k]).getD (n+2) 0 ≤ xs.getD n 0 := by
    by_contra! h
    have ht := (width_iff (glRaw_sorted xs [k]) _ _).mpr h
    have hu := (width_iff hs (xs.getD n 0) n).not.mpr (lt_irrefl _)
    rw [glRaw_width] at ht
    have ha := width_le [k] (xs.getD n 0)
    change width [k] (xs.getD n 0) ≤ 1 at ha
    omega
  constructor
  · induction i with
    | zero => simp [glRaw_sum]
    | succ i ih =>
      rw [ranks_step,ranks_step xs] at ih
      have := hm i
      omega
  · by_cases h : position xs k ≤ i
    · exact (pair_raw_right hs h).le
    induction h' : position xs k - i generalizing i with
    | zero => omega
    | succ m ih =>
      have hl : ranks (glRaw xs [k]) (i+1+2) ≤ ranks xs (i+1) := by
        by_cases hi : position xs k ≤ i+1
        · exact (pair_raw_right hs hi).le
        exact ih (i+1) hi (by omega)
      rw [ranks_step,ranks_step xs]
      change ranks (glRaw xs [k]) (i+2+1) ≤ ranks xs (i+1) at hl
      have := hn i
      omega

theorem le_pair_raw (hs : xs.SortedGE) (hg : ConvexRanks g)
    (hl : ∀ i, g i ≤ ranks xs i + 2*k) (hr : ∀ i, g (i+2) ≤ ranks xs i) (n : ℕ) :
    g n ≤ ranks (glRaw xs [k]) n := by
  rcases le_or_gt n (position xs k) with h|h
  · rw [pair_raw_left hs h]; exact hl n
  by_cases he : n = position xs k+1
  · rw [he,pair_raw_middle hs]
    have := hg (position xs k)
    have := hl (position xs k)
    have := hr (position xs k)
    omega
  rw [show n = n-2+2 by omega,pair_raw_right hs (by omega)]
  exact hr _

theorem repaired_add (o : Bool) (g : ℕ → ℕ) (k i : ℕ) :
    repaired o (fun n ↦ g n + 2*k) i = repaired o g i + 2*k := by
  dsimp only [repaired,roundEven]
  split_ifs <;> omega

theorem pair_repair (hs : xs.SortedGE) (hg : ConvexRanks g) (he : EvenRanks o g)
    (h : ∀ i, g i ≤ ranks (glRaw xs [k]) i) :
    ∀ i, g i ≤ ranks (glRaw (collapse o xs) [k]) i := by
  apply le_pair_raw (collapse_partition hs o).sorted hg
  · intro i
    rw [collapse_ranks hs,← repaired_add]
    exact le_repaired hg he (fun n ↦ (h n).trans (pair_raw_bounds hs k n).1) i
  · intro i
    rw [collapse_ranks hs]
    apply le_repaired (g := fun n ↦ g (n+2)) _ _ _ i
    · exact fun j ↦ hg (j+2)
    · exact fun j hj ↦ he (j+2) (by omega)
    · exact fun j ↦ (h _).trans (pair_raw_bounds hs k j).2

theorem pair_collapse (hs : xs.SortedGE) (o : Bool) (k i : ℕ) :
    ranks (glInduce o xs [k]) i = ranks (glInduce o (collapse o xs) [k]) i := by
  have ha := collapse_partition (glRaw_sorted xs [k]) o
  have hb := collapse_partition (glRaw_sorted (collapse o xs) [k]) o
  apply le_antisymm
  · unfold glInduce
    rw [collapse_ranks (glRaw_sorted (collapse o xs) [k])]
    apply le_repaired ha.convex ha.even _ i
    apply pair_repair hs ha.convex ha.even
    intro n
    rw [collapse_ranks (glRaw_sorted _ _)]
    exact repaired_le _ _ _
  · unfold glInduce
    rw [collapse_ranks (glRaw_sorted xs [k])]
    apply le_repaired hb.convex hb.even _ i
    have hl (j) : ranks (collapse o (glRaw (collapse o xs) [k])) j ≤
        ranks (glRaw (collapse o xs) [k]) j := by
      rw [collapse_ranks (glRaw_sorted _ _)]
      exact repaired_le _ _ _
    have hr (j) : ranks (collapse o xs) j ≤ ranks xs j := by
      rw [collapse_ranks hs]; exact repaired_le _ _ _
    have ht := pair_raw_bounds (collapse_partition hs o).sorted k
    exact le_pair_raw hs hb.convex
      (fun n ↦ (hl n).trans ((ht n).1.trans (Nat.add_le_add_right (hr n) _)))
      (fun n ↦ (hl _).trans ((ht n).2.trans (hr n)))

theorem raw_step (xs : DualPart) (k : ℕ) (bs : DualPart) :
    glRaw xs (k :: bs) = glRaw (glRaw xs bs) [k] := by
  apply List.Perm.eq_of_pairwise' (glRaw_sorted _ _).pairwise (glRaw_sorted _ _).pairwise
  have h := glRaw_step (glRaw xs bs) k []
  rw [glRaw_nil (glRaw_sorted _ _)] at h
  exact (glRaw_step xs k bs).trans h.symm

theorem induction_step (o : Bool) (xs : DualPart) (k : ℕ) (bs : DualPart) (i : ℕ) :
    ranks (glInduce o xs (k :: bs)) i = ranks (glInduce o (glInduce o xs bs) [k]) i := by
  rw [glInduce,raw_step]
  exact pair_collapse (glRaw_sorted _ _) o k i

end BMSZ.Orbit.Levi
