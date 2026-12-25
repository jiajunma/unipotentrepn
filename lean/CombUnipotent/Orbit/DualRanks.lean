import CombUnipotent.Orbit.Levi
import CombUnipotent.Orbit.Algorithm

/-!
# Characterization of the BV columns by ranks

For a dual partition λ let q be the *bad* row parity (0 or 1).
Every output power rank at j is at most the tail sum of λ after j
rows plus q. It is within one of this bound. Off the parity-constrained
indices, a loss at positive j is forced by two equal adjacent heights
and the losses at j-1 and j+1.
-/

namespace BMSZ.Orbit
open DualPart

variable {xs ys zs : DualPart} {o : Bool} {j p q : ℕ} {γ : RootType}

/-- Parity of the repeated rows in the bad part in [BMSZb, (2.9)]. -/
def badParity (γ : RootType) := 1 - (oddRows γ).toNat

theorem badParity_add (γ : RootType) : badParity γ + (oddRows γ).toNat = 1 := by
  cases γ <;> rfl

structure BVBounds (o : Bool) (q : ℕ) (xs ys : DualPart) : Prop where
  bounds : ∀ i, ranks ys i ≤ ranks xs i + q ∧ ranks xs i + q ≤ ranks ys i + 1
  pinned : ∀ i, (i+1)%2 ≠ o.toNat → ranks ys (i+1) < ranks xs (i+1) + q →
    xs.getD i 0 = xs.getD (i+1) 0 ∧
    ranks ys i < ranks xs i + q ∧ ranks ys (i+2) < ranks xs (i+2) + q

theorem BVBounds.close (h : BVBounds o q xs ys) (i : ℕ) :
    xs.getD i 0 ≤ ys.getD i 0 + 1 ∧ ys.getD i 0 ≤ xs.getD i 0 + 1 := by
  have := h.bounds i
  have := h.bounds (i+1)
  have := ranks_step xs i
  have := ranks_step ys i
  omega

theorem BVBounds.maximal (h : BVBounds o q xs ys) (hy : Partition o ys)
    (hz : Partition o zs) (hs : ys.sum = zs.sum) (hb : ∀ j, ranks zs j ≤ ranks xs j + q) :
    Dominates ys zs := by
  have force (j : ℕ) (hj : j % 2 = o.toNat) : ranks zs j ≤ ranks ys j := by
    have := hz.even j hj
    have := hy.even j hj
    have := (h.bounds j).2
    have := hb j
    omega
  apply (dominates_iff_ranks hs).mpr
  change ∀ j, ranks zs j ≤ ranks ys j
  rintro (_|i)
  · simpa using hs.ge
  by_cases hi : (i+1)%2 = o.toNat
  · exact force _ hi
  have hh := (h.bounds (i+1)).2
  by_cases he : ranks ys (i+1) < ranks xs (i+1) + q
  · obtain ⟨ht,hl,hr⟩ := h.pinned i hi he
    have ho : o.toNat ≤ 1 := by cases o <;> decide
    have := force i (by omega)
    have := force (i+2) (by omega)
    have := hz.convex i
    have := ranks_step xs i
    have h' := ranks_step xs (i+1)
    rw [show i+1+1=i+2 from rfl] at h'
    omega
  · exact (hb _).trans (le_of_not_gt he)

private theorem pair_total {p : ℕ}
    (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (hg : ∀ x ∈ xs, x%2=p)
    (hl : p = 1 → xs.length % 2 = 1) (hq : p+q=1) :
    (bvPairs xs).sum + 1 = xs.sum + q := by
  have := (bvPairs_spec xs p hs hp hg).sum
  rcases show p = 0 ∨ p = 1 by omega with h|h
  · simp [h] at this; omega
  · rw [h,hl h] at this; omega

theorem bvPairs_bounds {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x)
    (hg : ∀ x ∈ xs, x%2=p) (hl : p = 1 → xs.length % 2 = 1) (hq : p+q=1) :
    BVBounds false q xs (bvPairs xs) := by
  have ht := pair_total hs hp hg hl hq
  match xs with
  | [] =>
    constructor
    · intro i
      simp [bvPairs]; omega
    · intro i _ h
      simp [bvPairs,List.getD] at h ⊢
      exact h
  | [x] =>
    have hm := hg x (by simp)
    have he : ranks (bvPairs [x]) 1 = q := by
      rw [bvPairs]
      split_ifs <;> simp <;> omega
    have hn (i : ℕ) : ranks (bvPairs [x]) (i+2) = 0 := by
      rw [bvPairs]; split_ifs <;> simp
    constructor
    · rintro (_|_|i)
      · simp only [ranks_zero]; omega
      · rw [he]; simp
      · rw [hn]; simp; omega
    · rintro (_|_|i) hi h
      · rw [he] at h; simp at h
      · contradiction
      · rw [hn] at h
        rw [hn,hn (i+2)]
        simp [List.getD] at h ⊢
        exact h
  | x :: y :: xs =>
    simp only [List.forall_mem_cons] at hp hg
    have hl' : p = 1 → xs.length % 2 = 1 := by
      intro he
      have hh := hl he
      simp only [List.length_cons] at hh
      omega
    have hs' : xs.SortedGE := hs.pairwise.tail.tail.sortedGE
    have hd := pair_total hs' hp.2.2 hg.2.2 hl' hq
    have ih := bvPairs_bounds hs' hp.2.2 hg.2.2 hl' hq
    have he : ranks (bvPairs (x :: y :: xs)) 1 = y + (bvPairs xs).sum +
        if x = y then 0 else 1 := by
      rw [bvPairs]
      split <;> simp
      omega
    have hn (i : ℕ) :
        ranks (bvPairs (x :: y :: xs)) (i+2) = ranks (bvPairs xs) i := by
      rw [bvPairs]; split <;> rfl
    constructor
    · rintro (_|_|i)
      · simp only [ranks_zero]; omega
      · rw [he,ranks_cons,ranks_zero,List.sum_cons]
        split <;> omega
      · rw [hn]; exact ih.bounds i
    · rintro (_|_|i) hi h
      · rw [he,ranks_cons,ranks_zero,List.sum_cons] at h
        refine ⟨show x=y from ?_,show (bvPairs (x::y::xs)).sum < _ from ?_,?_⟩
        · split at h <;> omega
        · rw [ranks_zero]; omega
        · rw [hn]; exact hd.symm ▸ Nat.lt_succ_self _
      · contradiction
      · rw [hn (i+1)] at h
        rw [hn,hn (i+2)]
        exact ih.pinned i (by omega) h

theorem BVBounds.prepend (h : BVBounds false q xs ys) (ht : ys.sum + 1 = xs.sum + q)
    (x : ℕ) : BVBounds true q (x::xs) ((x+1)::ys) := by
  constructor
  · rintro (_|i)
    · simp only [ranks_zero,List.sum_cons]; omega
    · exact h.bounds i
  · rintro (_|i) hi he
    · contradiction
    · exact h.pinned i (by simp at hi ⊢; omega) he

theorem bvCols_bounds (h : OrbitInput xs γ) :
    BVBounds (orthogonal (ordinary γ)) (badParity γ) xs (bvCols xs γ) := by
  have hq := (Nat.add_comm _ _).trans (badParity_add γ)
  cases γ with
  | C => exact bvPairs_bounds h.sorted h.positive h.row_mod (fun _ ↦ h.length_C rfl) hq
  | M => exact bvPairs_bounds h.sorted h.positive h.row_mod (by simp [oddRows]) hq
  | Bplus | Bminus | D =>
    cases xs with
    | nil =>
      constructor
      · rintro (_|i) <;> simp [bvCols,bvPairs,badParity,oddRows]
      · rintro (_|i) hi he
        · contradiction
        · simp [bvCols,bvPairs,badParity,oddRows,List.getD] at he ⊢
    | cons x xs =>
      have ht := h.tail
      have tailLength {δ : RootType} (hh : OrbitInput xs δ)
          (hδ : δ = .C ∨ δ = .M) : (oddRows δ).toNat = 1 → xs.length % 2 = 1 := by
        rcases hδ with rfl | rfl
        · exact fun _ ↦ hh.length_C rfl
        · simp [oddRows]
      have hl := tailLength ht (by simp [RootType.dualDescent])
      exact (bvPairs_bounds ht.sorted ht.positive ht.row_mod hl hq).prepend
        (pair_total ht.sorted ht.positive ht.row_mod hl hq) x

/-- A cut with odd tail sum away from the required parity can
only pass through a repeated bad row. -/
structure DualParity (o : Bool) (q : ℕ) (xs : DualPart) : Prop where
  zero : o = true → xs.sum % 2 = 0
  cut : ∀ j, (j+1)%2 ≠ o.toNat → ranks xs (j+1) % 2 = 1 →
    xs.getD j 0 = xs.getD (j+1) 0 ∧ xs.getD j 0 % 2 = q

theorem uniform_sum_mod {p : ℕ} (h : ∀ x ∈ xs, x%2 = p) :
    xs.sum % 2 = (xs.length * p) % 2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    rw [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem unforced_even (h : OrbitInput xs γ) (hj : j%2 ≠ (orthogonal (ordinary γ)).toNat) :
    ranks xs j % 2 = 0 := by
  have he := uniform_sum_mod (xs := xs.drop j) (p := (oddRows γ).toNat)
    (fun x hx ↦ h.row_mod x (List.mem_of_mem_drop hx))
  rw [List.length_drop] at he
  unfold ranks
  rw [he]
  cases γ <;> simp [oddRows,orthogonal,ordinary] at hj ⊢
  · have := h.length_C rfl; omega
  · have := h.length_D rfl; omega

theorem dualParity_good (h : OrbitInput xs γ) :
    DualParity (orthogonal (ordinary γ)) (badParity γ) xs := by
  constructor
  · intro ho
    exact unforced_even (j := 0) h (by simp [ho])
  · intro j hj he
    rw [unforced_even h hj] at he
    contradiction

/-- Simultaneous data for a dual partition and its proposed BV columns. -/
structure BVData (o : Bool) (q : ℕ) (xs ys : DualPart) : Prop where
  sorted : xs.SortedGE
  valid : Partition o ys
  source : DualParity o q xs
  estimate : BVBounds o q xs ys
  initial : o = true → ys.sum = xs.sum + q
  keep : ∀ i, 0 < xs.getD i 0 → xs.getD i 0 % 2 = q → ys.getD i 0 = xs.getD i 0

theorem bvData_good (h : OrbitInput xs γ) :
    BVData (orthogonal (ordinary γ)) (badParity γ) xs (bvCols xs γ) := by
  refine ⟨h.sorted,partition_bv h,dualParity_good h,bvCols_bounds h,?_,?_⟩
  · rw [(bvCols_spec h).dimension]
    cases γ <;> simp [ordinary,orthogonal,badParity,oddRows,orbitDim]
  · intro i hi he
    have hx : xs.getD i 0 ∈ xs := by
      rw [List.getD_eq_getElem?_getD] at hi ⊢
      cases ha : xs[i]? with
      | none => simp [ha] at hi
      | some x => exact List.mem_of_getElem? ha
    have := h.row_mod _ hx
    have := badParity_add γ
    omega

end BMSZ.Orbit
