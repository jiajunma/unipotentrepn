import CombUnipotent.CountingProof.Count

/-!
# The zero dual orbit for even special orthogonal groups

For the partition with `2*n` unit rows, the three tail classes contribute
`1`, `n` and `n-1` at the split signature. We compute the entries of the
signature recurrence directly, independently of the Weyl group calculation.
-/

namespace BMSZ.Counting
open DualPart Orbit SignatureCounts

namespace SplitZero
open SignatureCounts.Dense

private def rows (n : ℕ) : DualPart := List.replicate (2*n) 1

private def vector (n : ℕ) : Dense.Vector := compute false (rows n)

/-- Restoring two unit rows gives the same update even for the terminal pair. -/
private theorem update (n : ℕ) :
    vector (n+1) =
      ⟨pad 1 (vector n).d,
       plus (plus (pad 2 (vector n).d) (pad 1 (vector n).d)) (pad 1 (vector n).cr),
       plus (vector n).d (vector n).cr⟩ := by
  have h (m : ℕ) : rows (m+1) = 1 :: 1 :: rows m := by
    rw [rows, Nat.mul_succ, List.replicate_succ, List.replicate_succ]
    rfl
  unfold vector
  rw [h, compute]
  cases n with
  | zero => rfl
  | succ n =>
    have he : (rows (n+1)).head? = some 1 := by rw [h]; rfl
    rw [he]
    have hz (a : Poly) : plus a [] = a := by cases a <;> rfl
    generalize compute false (rows (n+1)) = v
    change Dense.Vector.mk _ _ (plus (plus v.d []) (plus v.cr [])) = _
    rw [hz v.d, hz v.cr]
    rfl

private theorem d_entry (n i : ℕ) : (vector n).d.getD i 0 = if i = n then 1 else 0 := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    rw [update]
    dsimp only
    rw [pad_entry, ih]
    split_ifs <;> omega

private theorem cr_entry (n i : ℕ) :
    (vector n).cr.getD i 0 = if i = n ∨ i = n+1 then n else 0 := by
  induction n generalizing i with
  | zero => simp [vector, rows, compute, ofTriple, ofTerms, times, recurse, List.getD]
  | succ n ih =>
    rw [update]
    dsimp only
    simp only [plus_entry, pad_entry, d_entry, ih]
    split_ifs <;> omega

private theorem s_entry (n i : ℕ) :
    (vector n).s.getD i 0 = if i+1 = n then n else if i = n then n-1 else 0 := by
  cases n with
  | zero => simp [vector, rows, compute, ofTriple, ofTerms, times, recurse, List.getD]
  | succ n =>
    rw [update]
    dsimp only
    simp only [plus_entry, d_entry, cr_entry]
    split_ifs <;> omega

/-- The signature coefficient in the three possible positions of a nonempty row. -/
def multiplicity (n p : ℕ) :=
  if p = n then 2*n else if p+1 = n ∨ p = n+1 then n else 0

private theorem all_entry {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (vector n).all.getD p 0 = multiplicity n p := by
  simp only [Dense.Vector.all, plus_entry, d_entry, cr_entry, s_entry, multiplicity]
  split_ifs <;> omega

private theorem valid (n : ℕ) : DualOrbit (rows n) (root .D) ∧ Form (rows n) .D (n,n) := by
  refine ⟨⟨List.Pairwise.sortedGE (List.pairwise_replicate.mpr (.inr le_rfl)),?_,?_,?_⟩,
    ⟨?_,?_⟩⟩
  · simp [rows, List.mem_replicate]
  · simp [rows, List.sum_replicate, root]
  · intro k _
    simp [rows, List.count_replicate]
    split <;> simp
  · simp [rows, orbitDim, root, List.sum_replicate, two_mul]
  · simp [RowOK, oddFree, quaternionic]

private theorem no_pairs (n : ℕ) : factor (rows n) .D = 1 := by
  unfold factor
  rw [Finset.filter_false_of_mem]
  · simp
  · intro k _
    simp only [rows, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> decide

private theorem good_eq (n : ℕ) : good (rows n) .D = rows n := by
  simp [good, goodRows, parityRows, root, oddRows, rows]

private theorem degree (n : ℕ) : orbitDim (rows n) (bdLabel false) = 2*n := by
  simp [rows, orbitDim, bdLabel, List.sum_replicate]

/-- Literal multiplicities of the paintings, including signatures outside the support. -/
theorem coefficient {n : ℕ} (hn : 0 < n) (p q : ℕ) :
    coeff (signatureTerms (List.replicate (2*n) 1) .D ∅) (p,q) =
      if p+q = 2*n then multiplicity n p else 0 := by
  have h : OrbitInput (rows n) (bdLabel false) := by
    rw [← good_eq n]
    exact (valid n).1.good
  have hw : ∅ ∈ selections (rows n) (bdLabel false) :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  refine (bdCount_eq (b := false) h hw (p,q)).trans ?_
  rw [bdCount, degree]
  exact if_congr Iff.rfl (all_entry hn p) rfl

/-- All paintings, with signature and multiplicity, in arbitrary order. -/
theorem distribution {n : ℕ} (hn : 0 < n) :
    (signatureTerms (List.replicate (2*n) 1) .D ∅).Perm
      (List.replicate n (n-1,n+1) ++ List.replicate (2*n) (n,n) ++
        List.replicate n (n+1,n-1)) := by
  apply List.perm_iff_count.mpr
  rintro ⟨p,q⟩
  change coeff _ (p,q) = _
  rw [coefficient hn]
  simp only [List.count_append, List.count_replicate, beq_iff_eq, Prod.mk.injEq, multiplicity]
  split_ifs <;> omega

theorem input (n : ℕ) : OrbitInput (List.replicate (2*n) 1) (bdLabel false) := by
  change OrbitInput (rows n) (bdLabel false)
  rw [← good_eq n]
  exact (valid n).1.good

/-- The split coefficient before adding the three tail classes. -/
theorem split_entries {n : ℕ} (hn : 0 < n) (t : TailClass) :
    coeff ((recurse false (List.replicate (2*n) 1)).get t) (n,n) =
      match t with
      | .DD => 1
      | .RC => n
      | .SS => n-1 := by
  have hw : ∅ ∈ selections (rows n) (bdLabel false) :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hh : OrbitInput (rows n) (bdLabel false) := input n
  have hd (u : Exponent) (hu : u ∈ (recurse false (rows n)).get t) : u.1 + u.2 = 2*n := by
    have ha : u ∈ (recurse false (rows n)).all := by
      cases t <;> simp [Triple.get, Triple.all] at hu ⊢ <;> tauto
    have hp : ((recurse false (rows n)).all).Perm (signatureTerms (rows n) .D ∅) :=
      (byTail_recovers hh hw).all.symm
    rw [hp.mem_iff, rows, (distribution hn).mem_iff] at ha
    simp only [List.mem_append, List.mem_replicate] at ha
    rcases ha with ((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> dsimp <;> omega
  change coeff ((recurse false (rows n)).get t) (n,n) = _
  rw [((compute_spec false (rows n)) t).at_signature hd, ite_eq_left (by dsimp; omega)]
  change ((vector n).get t).getD n 0 = _
  cases t with
  | DD => simpa [Dense.Vector.get] using d_entry n n
  | RC => simpa [Dense.Vector.get] using cr_entry n n
  | SS => simpa [Dense.Vector.get] using s_entry n n

end SplitZero

open SplitZero

/-- For any signature the validated count agrees with the tridiagonal distribution.
Invalid dimensions are rejected even when the coefficient would vanish. -/
theorem count?_zero_D {n : ℕ} (hn : 0 < n) (p q : ℕ) (i : Branch) :
    count? (List.replicate (2*n) 1) .D (p,q) i =
      if p+q = 2*n then some (SplitZero.multiplicity n p) else none := by
  change count? (rows n) .D (p,q) i = _
  have hd : orbitDim (rows n) (root .D) = 2*n := degree n
  rw [count?]
  split
  · next h =>
    have hz : p+q = 2*n := h.2.dimension.trans hd
    have hb : bad (rows n) .D = [] := by
      simp [bad, glColumns, halfOther, root, oddRows, rows, halfPairs]
    have hr : Relevant (rows n) .D (p,q) i := by simp [Relevant, Fits, Exceptional, nb, hb]
    have he : reduced (rows n) .D (p,q) = (p,q) := by simp [reduced, TypeA.residual, nb, hb]
    dsimp only [count]
    rw [ite_eq_left hr, good_eq, hb, he, no_pairs, show glProduct [] .D = 1 by rfl,
      one_mul, one_mul, ite_eq_left hz]
    change some (bdCount false (rows n) (p,q)) = _
    rw [bdCount, degree, ite_eq_left hz]
    exact congrArg some (all_entry hn p)
  · next h =>
    refine (ite_eq_right (fun hz ↦ h ⟨(valid n).1, hz.trans hd.symm, ?_⟩)).symm
    simp [RowOK, oddFree, quaternionic]

/-- The validated count for the zero dual orbit in SO(n,n) for positive rank. -/
theorem count?_split_zero {n : ℕ} (hn : 0 < n) (i : Branch) :
    count? (List.replicate (2*n) 1) .D (n,n) i = some (2*n) := by
  rw [count?_zero_D hn, ite_eq_left (by omega), SplitZero.multiplicity, ite_eq_left rfl]

end BMSZ.Counting
