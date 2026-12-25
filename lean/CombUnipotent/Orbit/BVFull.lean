import CombUnipotent.Orbit.PairInsertion
import CombUnipotent.Orbit.RowChanges

/-!
# Two-stage Barbasch–Vogan duality for mixed parity

We compare the column calculations with the independent
Lusztig–Spaltenstein and special-orbit operations. This includes
the metaplectic sequence of [BMSZ23, (3)–(5)].
-/

namespace BMSZ.Orbit
open DualPart

variable {xs ys zs : DualPart} {o : Bool} {q j : ℕ} {γ : RootType}

/-- The first collapse cannot remove a rank needed at the second stage.
At a constrained index where the tail sum is odd, the cut goes through
a pair of bad rows. The two adjacent bounds for the target are then odd,
so evenness and convexity force the claimed extra unit. -/
theorem DualParity.forced (h : DualParity o q xs) (hy : Partition o ys)
    (hb : ∀ i, ranks ys i ≤ ranks xs i + q) (hj : j % 2 ≠ o.toNat) :
    ranks ys j ≤ ranks xs j - ranks xs j % 2 + q := by
  have hi := hb j
  by_cases he : ranks xs j % 2 = 0
  · omega
  cases j with
  | zero =>
    have ho : o = true := by cases o <;> simp_all
    exact (he (h.zero ho)).elim
  | succ i =>
    obtain ⟨ht,hq⟩ := h.cut i hj (by omega)
    have ho : o.toNat ≤ 1 := by cases o <;> decide
    have := hy.even i (by omega)
    have := hy.even (i+2) (by omega)
    have := hb i
    have := hb (i+2)
    have := hy.convex i
    have := ranks_step xs i
    have ha := ranks_step xs (i+1)
    rw [show i+1+1=i+2 from rfl] at ha
    omega

theorem DualParity.le_LS (h : DualParity o q xs) (hs : xs.SortedGE) (hy : Partition o ys)
    (hb : ∀ i, ranks ys i ≤ ranks xs i + q) (j : ℕ) :
    ranks ys j ≤ ranks (collapse (!o) xs) j + q := by
  rw [collapse_ranks hs]
  have ho : o.toNat + (!o).toNat = 1 := by cases o <;> rfl
  by_cases he : j%2 = (!o).toNat
  · rw [repaired_forced he]
    exact h.forced hy hb (by omega)
  cases j with
  | zero =>
    simp only [repaired,ite_eq_right he,ite_true]
    exact hb 0
  | succ j =>
    rw [repaired_between (sorted_iff_convex.mp hs) he]
    split
    · have := h.forced (j := j) hy hb (by omega)
      have := h.forced (j := j+2) hy hb (by omega)
      have := hy.convex j
      omega
    · exact hb _

/-- q=1 for B and M, so extend the first row. -/
def extendRow (q : ℕ) (xs : DualPart) := if q = 1 then rowPlus xs else xs

/-- The target is symplectic for C and M, so shorten the last row. -/
def changeSize (o : Bool) (q : ℕ) (xs : DualPart) :=
  if o then extendRow q xs else rowMinus (extendRow q xs)

theorem extendRow_sorted (hs : xs.SortedGE) (q : ℕ) : (extendRow q xs).SortedGE := by
  rw [extendRow]; split
  · exact rowPlus_sorted hs
  · exact hs

theorem extendRow_sum (hs : xs.SortedGE) (hq : q ≤ 1) :
    (extendRow q xs).sum = xs.sum + q := by
  rw [extendRow]; split
  · exact (rowPlus_sum hs).trans (by omega)
  · omega

theorem changeSize_sorted (hs : xs.SortedGE) (o : Bool) (q : ℕ) :
    (changeSize o q xs).SortedGE := by
  rw [changeSize]; split
  · exact extendRow_sorted hs q
  · exact rowMinus_sorted (extendRow_sorted hs q)

theorem changeSize_sum (hs : xs.SortedGE) (hq : q ≤ 1)
    (hn : (!o).toNat ≤ xs.sum + q) :
    (changeSize o q xs).sum + (!o).toNat = xs.sum + q := by
  have ht := extendRow_sum hs hq
  cases o with
  | true => exact ht
  | false =>
    exact (rowMinus_sum (extendRow_sorted hs q)
      (show 1 ≤ (extendRow q xs).sum from hn.trans_eq ht.symm)).trans ht

theorem changeSize_le (hs : xs.SortedGE) (hq : q ≤ 1) (hn : (!o).toNat ≤ xs.sum + q)
    (i : ℕ) : ranks (changeSize o q xs) i ≤ ranks xs i + q := by
  have he : ranks (extendRow q xs) i ≤ ranks xs i + q := by
    rw [extendRow]
    split
    · subst q; exact rowPlus_ranks hs i
    · exact Nat.le_add_right _ _
  cases o with
  | true => exact he
  | false =>
    exact (rowMinus_ranks (extendRow_sorted hs q)
      (hn.trans_eq (extendRow_sum hs hq).symm) i).trans he

theorem le_changeSize (hs : xs.SortedGE) (hq : q ≤ 1) (hy : ys.SortedGE)
    (hn : ys.sum + (!o).toNat = xs.sum + q) (hb : ∀ i, ranks ys i ≤ ranks xs i + q)
    (i : ℕ) : ranks ys i ≤ ranks (changeSize o q xs) i := by
  have he (j : ℕ) : ranks ys j ≤ ranks (extendRow q xs) j := by
    rw [extendRow]
    split
    · subst q; exact le_rowPlus hs hy hb j
    · have := hb j; omega
  cases o with
  | true => exact he i
  | false =>
    apply le_rowMinus (extendRow_sorted hs q) hy _ he
    rw [extendRow_sum hs hq,← hn]; simp

/-- Raw input to the final collapse. Type D has only one collapse. -/
def bvRaw (o : Bool) (q : ℕ) (xs : DualPart) :=
  if o = true ∧ q = 0 then xs else changeSize o q (collapse (!o) xs)

/-- Duality computed directly from the complete dual partition.
The intermediate lists may contain terminal zero columns. -/
def bvFull (xs : DualPart) (γ : RootType) :=
  let o := orthogonal (ordinary γ)
  collapse o (bvRaw o (badParity γ) xs)

theorem bvRaw_sorted (hs : xs.SortedGE) (o : Bool) (q : ℕ) : (bvRaw o q xs).SortedGE := by
  rw [bvRaw]; split
  · exact hs
  · exact changeSize_sorted (collapse_partition hs _).sorted _ _

theorem BVData.raw (h : BVData o q xs ys) (hq : q ≤ 1)
    (hn : ys.sum + (!o).toNat = xs.sum + q) :
    IsCollapse o (bvRaw o q xs) ys := by
  have ht := h.estimate.bounds
  rw [bvRaw]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    have hs : ys.sum = xs.sum := h.initial rfl
    refine ⟨h.valid,hs,(dominates_iff_ranks hs.symm).mpr (fun i ↦ (ht i).1),?_⟩
    intro zs hz hsize hd
    exact h.estimate.maximal h.valid hz (hs.trans hsize.symm)
      ((dominates_iff_ranks hsize.symm).mp hd)
  · have hls := collapse_spec (o := !o) h.sorted (by simpa using h.source.zero)
    have hl := hls.valid.sorted
    rw [← hls.size] at hn
    have hn' : (!o).toNat ≤ (collapse (!o) xs).sum + q := by omega
    have hs : ys.sum = (changeSize o q (collapse (!o) xs)).sum :=
      Nat.add_right_cancel (hn.trans (changeSize_sum hl hq hn').symm)
    refine ⟨h.valid,hs,(dominates_iff_ranks hs.symm).mpr ?_,?_⟩
    · exact le_changeSize hl hq h.valid.sorted hn
        (h.source.le_LS h.sorted h.valid (fun i ↦ (ht i).1))
    · intro zs hz hsize hd
      apply h.estimate.maximal h.valid hz (hs.trans hsize.symm)
      have hr := (dominates_iff_ranks hsize.symm).mp hd
      have hb := (dominates_iff_ranks hls.size.symm).mp hls.below
      exact fun j ↦ ((hr j).trans (changeSize_le hl hq hn' j)).trans
        (Nat.add_le_add_right (hb j) _)

theorem BVData.full (h : BVData (orthogonal (ordinary γ)) (badParity γ) xs ys)
    (hn : ys.sum + (!(orthogonal (ordinary γ))).toNat = xs.sum + badParity γ) :
    IsCollapse (orthogonal (ordinary γ))
      (bvRaw (orthogonal (ordinary γ)) (badParity γ) xs) (bvFull xs γ) ∧
    ∀ j, (bvFull xs γ).getD j 0 = ys.getD j 0 := by
  have hq : badParity γ ≤ 1 := by unfold badParity; omega
  have hc := h.raw hq hn
  have ht := collapse_spec (o := orthogonal (ordinary γ))
    (bvRaw_sorted h.sorted _ (badParity γ)) (by
      rw [← hc.size]
      intro ho
      exact h.valid.even 0 (by simp [ho]))
  exact ⟨ht,ht.unique hc⟩

/-- The four concrete prescriptions. The transposed input is stored
by columns, so its initial list is precisely the list of dual rows. -/
theorem bvFull_orthogonal (xs : DualPart) :
    bvFull xs .Bplus = collapse true (rowPlus (collapse false xs)) ∧
    bvFull xs .Bminus = bvFull xs .Bplus ∧
    bvFull xs .D = collapse true xs := by
  exact ⟨rfl,rfl,rfl⟩

theorem bvFull_symplectic (xs : DualPart) :
    bvFull xs .C = collapse false (rowMinus (collapse true xs)) ∧
    bvFull xs .M = collapse false (rowMinus (rowPlus (collapse true xs))) := by
  exact ⟨rfl,rfl⟩

theorem bvFull_sorted (xs : DualPart) (hs : xs.SortedGE) (γ : RootType) :
    (bvFull xs γ).SortedGE :=
  (collapse_partition (bvRaw_sorted hs _ _) _).sorted

theorem bv_dimension_balance (h : OrbitInput xs γ) :
    (bvCols xs γ).sum + (!(orthogonal (ordinary γ))).toNat = xs.sum + badParity γ := by
  rw [(bvCols_spec h).dimension]
  cases γ <;> simp [orthogonal,ordinary,orbitDim,badParity,oddRows]
  cases xs with
  | nil => have := h.length_C rfl; contradiction
  | cons x xs => have := h.head_pos; simp; omega

/-- The pair-by-pair rule of Definition 4.5 agrees with the
collapse definition on every good-parity orbit. -/
theorem bvFull_good (h : OrbitInput xs γ) :
    diagram (bvFull xs γ) (bvFull_sorted xs h.sorted γ) = bvDiagram h :=
  diagram_eq _ (bvCols_spec h).sorted ((bvData_good h).full (bv_dimension_balance h)).2

theorem bvFull_mixed (h : OrbitInput xs γ) (hb : ∀ k ∈ ys, 0 < k ∧ k%2 = badParity γ)
    (i : ℕ) :
    (bvFull (glRaw xs ys) γ).getD i 0 = (glRaw (bvCols xs γ) ys).getD i 0 := by
  apply (((bvData_good h).glRaw hb).full _).2
  rw [glRaw_sum,glRaw_sum]
  have := bv_dimension_balance h
  omega

/-- [BMSZb, (2.11)] at the level of partitions. The GL orbit has
columns ys, hence it is the transpose of the half bad part. -/
theorem lemma_2_17_gl (h : OrbitInput xs γ) (hb : ∀ k ∈ ys, 0 < k ∧ k%2 = badParity γ) :
    diagram (bvFull (glRaw xs ys) γ) (bvFull_sorted _ (glRaw_sorted _ _) γ) =
      diagram (glInduce (orthogonal (ordinary γ)) (bvCols xs γ) ys)
        (glInduce_spec (partition_bv h) ys).valid.sorted := by
  apply diagram_eq
  rw [glInduce_bv h hb]
  exact bvFull_mixed h hb

end BMSZ.Orbit
