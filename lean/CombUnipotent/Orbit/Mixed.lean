import CombUnipotent.Orbit.BVFull

/-!
# Canonical decomposition and nilpotent induction in counting, §2.6

The input is the complete partition in rows, including all repeated
bad-parity parts. The two components of (2.9) are recovered from the
rows, without a supplied decomposition.
-/

namespace BMSZ.Orbit
open DualPart

variable {xs ys zs : DualPart} {p : ℕ} {γ : RootType}

/-- Keep the first row in each pair. Used only on a list in which
every length occurs with even multiplicity. -/
def halfPairs : DualPart → DualPart
  | [] | [_] => []
  | x :: _ :: xs => x :: halfPairs xs

theorem halfPairs_sublist (xs : DualPart) : (halfPairs xs).Sublist xs := by
  match xs with
  | [] | [_] => simp [halfPairs]
  | x::y::xs =>
    rw [halfPairs]
    exact ((halfPairs_sublist xs).cons y).cons_cons x

theorem halfPairs_perm (xs : DualPart) (hs : xs.SortedGE)
    (hc : ∀ k, xs.count k % 2 = 0) : (halfPairs xs ++ halfPairs xs).Perm xs := by
  match xs with
  | [] => exact List.Perm.refl _
  | [x] => have := hc x; simp at this
  | x :: y :: xs =>
    have hxy : x = y := by
      have hx := hc x
      rw [List.count_cons_self] at hx
      have hm := List.count_pos_iff.mp (show 0 < (y::xs).count x by omega)
      have hl := (List.pairwise_cons.mp hs.pairwise).1 y (by simp)
      rcases List.mem_cons.mp hm with hh|ht
      · exact hh
      · exact le_antisymm ((List.pairwise_cons.mp hs.pairwise.tail).1 x ht) hl
    subst y
    have ht (k : ℕ) : xs.count k % 2 = 0 := by
      have := hc k
      simp only [List.count_cons] at this
      split at this <;> omega
    have ih := halfPairs_perm xs hs.pairwise.tail.tail.sortedGE ht
    rw [halfPairs,List.cons_append]
    exact (List.perm_middle.trans (ih.cons x)).cons x

/-- First component of the parity decomposition, with original order. -/
def parityRows (xs : DualPart) (p : ℕ) := xs.filter fun x ↦ x%2 == p

/-- Half of the complement. -/
def halfOther (xs : DualPart) (p : ℕ) := halfPairs (xs.filter fun x ↦ !(x%2 == p))

theorem mem_parityRows {k : ℕ} :
    k ∈ parityRows xs p ↔ k ∈ xs ∧ k%2=p := by simp [parityRows]

theorem mem_halfOther {k : ℕ} (hk : k ∈ halfOther xs p) : k ∈ xs ∧ k%2 ≠ p := by
  have := (halfPairs_sublist _).subset hk
  simpa using this

theorem parityRows_sorted (h : xs.SortedGE) (p : ℕ) : (parityRows xs p).SortedGE :=
  (h.pairwise.filter _).sortedGE

theorem halfOther_sorted (h : xs.SortedGE) (p : ℕ) : (halfOther xs p).SortedGE :=
  ((h.pairwise.filter _).sublist (halfPairs_sublist _)).sortedGE

theorem decompose_parity (h : xs.SortedGE) (hc : ∀ k, k%2 ≠ p → xs.count k % 2 = 0) :
    glRaw (parityRows xs p) (halfOther xs p) = xs := by
  let test (x : ℕ) := x%2 == p
  let ds := xs.filter fun x ↦ !test x
  have hd : ds.SortedGE := (h.pairwise.filter _).sortedGE
  have ht (k : ℕ) : ds.count k % 2 = 0 := by
    by_cases he : k%2 = p
    · have hn : k ∉ ds := by simp [ds,test,he]
      rw [List.count_eq_zero.mpr hn]
    · unfold ds
      rw [List.count_filter (by simp [test,he])]
      exact hc k he
  apply List.Perm.eq_of_pairwise' (glRaw_sorted _ _).pairwise h.pairwise
  apply (glRaw_perm _ _).trans
  rw [List.append_assoc]
  exact ((halfPairs_perm ds hd ht).append_left _).trans (List.filter_append_perm test xs)

/-- Uniqueness of both parts, including the half multiplicities. -/
theorem unique_parity (h : xs.SortedGE) (hc : ∀ k, k%2 ≠ p → xs.count k % 2 = 0)
    (hy : ys.SortedGE) (hz : zs.SortedGE)
    (hg : ∀ k ∈ ys, k%2 = p) (hb : ∀ k ∈ zs, k%2 ≠ p)
    (he : glRaw ys zs = xs) : parityRows xs p = ys ∧ halfOther xs p = zs := by
  have hp := glRaw_perm ys zs
  rw [he] at hp
  have ht := glRaw_perm (parityRows xs p) (halfOther xs p)
  rw [decompose_parity h hc] at ht
  have both (k : ℕ) : (parityRows xs p).count k = ys.count k ∧
      (halfOther xs p).count k = zs.count k := by
    have hi := (ht.symm.trans hp).count_eq k
    simp only [List.count_append] at hi
    by_cases ha : k%2 = p
    · have h₁ : zs.count k = 0 := List.count_eq_zero.mpr fun hz ↦ hb k hz ha
      have h₂ : (halfOther xs p).count k = 0 :=
        List.count_eq_zero.mpr fun hx ↦ (mem_halfOther hx).2 ha
      omega
    · have h₁ : ys.count k = 0 := List.count_eq_zero.mpr fun hy ↦ ha (hg k hy)
      have h₂ : (parityRows xs p).count k = 0 :=
        List.count_eq_zero.mpr fun hx ↦ ha (mem_parityRows.mp hx).2
      omega
  exact ⟨List.Perm.eq_of_pairwise' (parityRows_sorted h _).pairwise hy.pairwise
    (List.perm_iff_count.mpr fun k ↦ (both k).1),
    List.Perm.eq_of_pairwise' (halfOther_sorted h _).pairwise hz.pairwise
    (List.perm_iff_count.mpr fun k ↦ (both k).2)⟩

/-- The dual orbit before good-parity reduction. The dual of C is
odd orthogonal. All other dual dimensions here are even. -/
structure DualOrbit (xs : DualPart) (γ : RootType) : Prop where
  sorted : xs.SortedGE
  positive : ∀ x ∈ xs, 0 < x
  size : xs.sum % 2 = if γ = .C then 1 else 0
  pairs : ∀ k, k%2 = badParity γ → xs.count k % 2 = 0

def goodRows (xs : DualPart) (γ : RootType) := parityRows xs (oddRows γ).toNat
def glColumns (xs : DualPart) (γ : RootType) := halfOther xs (oddRows γ).toNat

theorem DualOrbit.bad (h : DualOrbit xs γ) (k : ℕ) (hk : k%2 ≠ (oddRows γ).toNat) :
    xs.count k % 2 = 0 := by
  apply h.pairs
  have := badParity_add γ
  omega

theorem DualOrbit.decomposition (h : DualOrbit xs γ) :
    glRaw (goodRows xs γ) (glColumns xs γ) = xs := decompose_parity h.sorted h.bad

theorem DualOrbit.dimension (h : DualOrbit xs γ) :
    (goodRows xs γ).sum + 2 * (glColumns xs γ).sum = xs.sum :=
  (glRaw_sum _ _).symm.trans (congrArg List.sum h.decomposition)

theorem DualOrbit.good (h : DualOrbit xs γ) : OrbitInput (goodRows xs γ) γ := by
  have hg (k : ℕ) (hk : k ∈ goodRows xs γ) : k%2 = (oddRows γ).toNat :=
    (mem_parityRows.mp hk).2
  have ht := uniform_sum_mod hg
  have hd := h.dimension
  have hs := h.size
  refine ⟨parityRows_sorted h.sorted _,fun k hk ↦ h.positive _ (mem_parityRows.mp hk).1,
    fun k hk _ ↦ hg k hk,?_,?_⟩
  all_goals rintro rfl; simp [oddRows] at ht hs; omega

theorem DualOrbit.gl (h : DualOrbit xs γ) :
    ∀ k ∈ glColumns xs γ, 0 < k ∧ k%2 = badParity γ := by
  intro k hk
  obtain ⟨hm,hn⟩ := mem_halfOther hk
  have := badParity_add γ
  exact ⟨h.positive k hm,by omega⟩

theorem DualOrbit.gl_sorted (h : DualOrbit xs γ) : (glColumns xs γ).SortedGE :=
  halfOther_sorted h.sorted _

theorem DualOrbit.unique (h : DualOrbit xs γ) (hg : OrbitInput ys γ)
    (hz : zs.SortedGE) (hb : ∀ k ∈ zs, k%2 = badParity γ) (he : glRaw ys zs = xs) :
    goodRows xs γ = ys ∧ glColumns xs γ = zs := by
  apply unique_parity h.sorted h.bad hg.sorted hz hg.row_mod _ he
  intro k hk
  have := hb k hk
  have := badParity_add γ
  omega

/-- The full algorithm takes the unseparated orbit as input. -/
theorem DualOrbit.bv_columns (h : DualOrbit xs γ) (i : ℕ) :
    (bvFull xs γ).getD i 0 =
      (glRaw (bvCols (goodRows xs γ) γ) (glColumns xs γ)).getD i 0 := by
  have he := bvFull_mixed h.good h.gl i
  rw [h.decomposition] at he
  exact he

theorem lemma_2_17 (h : DualOrbit xs γ) :
    diagram (bvFull xs γ) (bvFull_sorted xs h.sorted γ) =
      diagram (glInduce (orthogonal (ordinary γ)) (bvCols (goodRows xs γ) γ) (glColumns xs γ))
        (glInduce_spec (partition_bv h.good) _).valid.sorted := by
  apply diagram_eq
  rw [glInduce_bv h.good h.gl]
  exact h.bv_columns

/-- The cardinality of the output and the actual space dimensions. -/
theorem DualOrbit.dimension_split (h : DualOrbit xs γ) :
    orbitDim xs γ = orbitDim (goodRows xs γ) γ + 2 * (glColumns xs γ).sum := by
  have hs := h.dimension
  cases γ <;> simp only [orbitDim] <;> try omega
  have hp : 0 < (goodRows xs .C).sum := by
    have hg := h.good
    generalize goodRows xs .C = l at hg ⊢
    cases l with
    | nil => have := hg.length_C rfl; contradiction
    | cons x l => have := hg.head_pos; simp; omega
  omega

theorem DualOrbit.bv_card (h : DualOrbit xs γ) :
    (diagram (bvFull xs γ) (bvFull_sorted xs h.sorted γ)).card = orbitDim xs γ := by
  rw [lemma_2_17 h,card_diagram,glInduce_size (partition_bv h.good),
    (bvCols_spec h.good).dimension,h.dimension_split]

theorem DualOrbit.row (h : DualOrbit xs γ) (i : ℕ) :
    (diagram (bvFull xs γ) (bvFull_sorted xs h.sorted γ)).rowLen i =
      (bvDiagram h.good).rowLen i +
        2 * (diagram (glColumns xs γ) h.gl_sorted).rowLen i := by
  have he := diagram_eq (bvFull_sorted xs h.sorted γ) (glRaw_sorted _ _) h.bv_columns
  rw [he]
  exact glRaw_rows (bvCols_spec h.good).sorted h.gl_sorted i

theorem DualOrbit.half_even (h : DualOrbit xs γ) (ho : γ = .C ∨ γ = .D) :
    (glColumns xs γ).sum % 2 = 0 := by
  have he := uniform_sum_mod (xs := glColumns xs γ) (p := 0)
    (fun k hk ↦ (h.gl k hk).2.trans (by rcases ho with rfl | rfl <;> rfl))
  simpa using he

theorem very_even_good_empty :
    (∀ x ∈ xs, x%2 = 0) ↔ goodRows xs .D = [] := by
  simp only [goodRows,parityRows,List.filter_eq_nil_iff,beq_iff_eq,oddRows,Bool.toNat_true]
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦ by omega

/-- Detection of the extra two-orbit case for D and D*. The labels on
the two SO orbits require geometric data in addition to this partition. -/
theorem very_even_iff (h : DualOrbit xs .D) :
    (∀ x ∈ xs, x%2 = 0) ↔
      ∀ i, (diagram (bvFull xs .D) (bvFull_sorted xs h.sorted .D)).rowLen i % 2 = 0 := by
  rw [very_even_good_empty]
  have he (i : ℕ) :
      (diagram (bvFull xs .D) (bvFull_sorted xs h.sorted .D)).rowLen i % 2 =
        width (bvCols (goodRows xs .D) .D) i % 2 := by
    rw [h.row]
    change ((diagram (bvCols (goodRows xs .D) .D) (bvCols_spec h.good).sorted).rowLen i +
      2 * _) % 2 = _
    rw [row_diagram]
    omega
  constructor
  · intro hz i
    rw [he,hz]; simp [bvCols,width]
  · intro ha
    by_contra! hn
    have hh := bv_first_gt_second h.good (Or.inr (Or.inr rfl)) (fun _ ↦ hn)
    let cs := bvCols (goodRows xs .D) .D
    let r := cs.getD 1 0
    have hs : cs.SortedGE := (bvCols_spec h.good).sorted
    have hp : 0 < width cs r := (width_iff hs r 0).mpr hh
    have hl : ¬1 < width cs r := fun hc ↦ (Nat.lt_irrefl _ ((width_iff hs r 1).mp hc))
    have hc : width cs r % 2 = 0 := (he r).symm.trans (ha r)
    omega

/-- Repeated heights, a nonempty good part, and a nonzero GL orbit. -/
theorem mixed_example :
    goodRows [5,4,4,3,2,2,1] .C = [5,3,1] ∧ glColumns [5,4,4,3,2,2,1] .C = [4,2] ∧
    List.filter (0 < ·) (bvFull [5,4,4,3,2,2,1] .C) = [4,4,4,4,2,2] ∧
    List.filter (0 < ·) (bvFull [6,5,5,4,2] .M) = [5,5,5,5,1,1] := by
  decide

end BMSZ.Orbit
