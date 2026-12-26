import CombUnipotent.Orbit.LeviMerge

/-! # A single added pair, at any position in the column diagram -/

namespace BMSZ.Orbit.Levi

variable {o : Bool} {xs : DualPart} {k i j : ℕ}

theorem singleton_sorted (k : ℕ) : ([k] : DualPart).SortedGE := by simp [List.sortedGE_iff_pairwise]

/-- The number of taller columns, with trailing zero padding allowed. -/
def position (xs : DualPart) (k : ℕ) := cut xs [k] 1

theorem pair_raw_left (hs : xs.SortedGE) (hi : i ≤ position xs k) :
    ranks (glRaw xs [k]) i = ranks xs i + 2*k := by
  have h := merge_rank hs (singleton_sorted k) (i := 0) (j := i) (Nat.zero_le _) hi
  simpa [add_comm] using h

theorem pair_raw_right (hs : xs.SortedGE) (hi : position xs k ≤ i) :
    ranks (glRaw xs [k]) (i+2) = ranks xs i := by
  by_cases he : i ≤ cut xs [k] 2
  · have h := merge_rank hs (singleton_sorted k) (i := 1) (j := i) hi he
    simpa [ranks,add_comm] using h
  · have hb : cut xs [k] 2 = xs.length+1+1 := by simp [cut]
    have hl := (glRaw_perm xs [k]).length_eq
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    rw [ranks_end (by omega : (glRaw xs [k]).length ≤ i+2),ranks_end (by omega : xs.length ≤ i)]

theorem pair_raw_middle (hs : xs.SortedGE) :
    ranks (glRaw xs [k]) (position xs k+1) = ranks xs (position xs k) + k := by
  have h := pair_raw_left hs (le_refl (position xs k))
  have ha : (glRaw xs [k]).getD (position xs k) 0 = k := by
    simpa [position] using pair_first hs (singleton_sorted k) 0
  rw [ranks_step,ha] at h
  omega

theorem pair_only_odd (hp : Partition o xs) (hi : i % 2 = o.toNat)
    (h : ranks (glRaw xs [k]) i % 2 = 1) : i = position xs k + 1 := by
  by_cases hl : i ≤ position xs k
  · rw [pair_raw_left hp.sorted hl] at h
    have := hp.even i hi
    omega
  by_contra he
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
  rw [add_comm,pair_raw_right hp.sorted (by omega)] at h
  have := hp.even n (by omega)
  omega

/-- Only the rank between the inserted columns can change. -/
theorem pair_unchanged (hp : Partition o xs) (hi : i ≠ position xs k + 1) :
    ranks (glInduce o xs [k]) i = ranks (glRaw xs [k]) i := by
  rw [glInduce,collapse_ranks (glRaw_sorted _ _)]
  by_cases he : i % 2 = o.toNat
  · rw [repaired_forced he]
    have hn : ranks (glRaw xs [k]) i % 2 ≠ 1 := mt (pair_only_odd hp he) hi
    omega
  cases i with
  | zero => simp [repaired,he]
  | succ i =>
    rw [repaired_between (sorted_iff_convex.mp (glRaw_sorted _ _)) he]
    have hb : o.toNat ≤ 1 := by cases o <;> decide
    split
    · rename_i h
      have := pair_only_odd hp (by omega : i%2 = o.toNat) h.2.1
      have := pair_only_odd hp (by omega : (i+2)%2 = o.toNat) h.2.2
      omega
    · rfl

theorem pair_left (hp : Partition o xs) (hi : i ≤ position xs k) :
    ranks (glInduce o xs [k]) i = ranks xs i + 2*k :=
  (pair_unchanged hp (by omega)).trans (pair_raw_left hp.sorted hi)

theorem pair_right (hp : Partition o xs) (hi : position xs k ≤ i) :
    ranks (glInduce o xs [k]) (i+2) = ranks xs i :=
  (pair_unchanged hp (by omega)).trans (pair_raw_right hp.sorted hi)

theorem pair_middle (hp : Partition o xs) :
    ranks (glInduce o xs [k]) (position xs k+1) = ranks xs (position xs k) + k ∨
    ranks (glInduce o xs [k]) (position xs k+1) + 1 = ranks xs (position xs k) + k := by
  rw [glInduce,collapse_ranks (glRaw_sorted _ _),← pair_raw_middle hp.sorted]
  have := repaired_close (sorted_iff_convex.mp (glRaw_sorted xs [k])) o (position xs k+1)
  have := repaired_le o (ranks (glRaw xs [k])) (position xs k+1)
  omega

theorem pair_columns (hp : Partition o xs) :
    let j := position xs k
    let ys := glInduce o xs [k]
    (ys.getD j 0 = k ∧ ys.getD (j+1) 0 = k) ∨
      (ys.getD j 0 = k+1 ∧ ys.getD (j+1) 0 + 1 = k) := by
  dsimp only
  have ha := ranks_step (glInduce o xs [k]) (position xs k)
  have hb := ranks_step (glInduce o xs [k]) (position xs k+1)
  rw [pair_left hp le_rfl] at ha
  rw [pair_right hp le_rfl] at hb
  rcases pair_middle (k := k) hp with h|h <;> omega

end BMSZ.Orbit.Levi
