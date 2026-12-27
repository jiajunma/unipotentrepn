import CombUnipotent.CountingProof.AConditions
import CombUnipotent.CountingProof.QuaternionicSupportUnitary

/-! # Relevance and support in unitary type

The rank test of (6.17)–(6.18) is applied to the entire bad part,
before the even-multiplicity test of Lemma 7.6. We distinguish the
two from the support of the fixed-signature fibre in Theorem 2.15.
-/

namespace BMSZ.TypeA
open Orbit Counting.Roots
open DualPart.Iteration (evenRowSum)

variable {xs g b : DualPart} {cv : Bool} {z : Signs}

/-- Rank n_b in (6.12) for either unitary label. -/
def badSize (cv : Bool) (xs : DualPart) := (other xs (required cv xs)).sum

/-- Numerical relevance in (6.17)–(6.18), with the real form checked
separately. No division by two precedes the parity test. -/
def URelevant (cv : Bool) (xs : DualPart) (z : Signs) : Prop :=
  badSize cv xs % 2 = 0 ∧ badSize cv xs ≤ 2 * min z.1 z.2

instance (cv : Bool) (xs : DualPart) (z : Signs) : Decidable (URelevant cv xs z) := by
  unfold URelevant
  infer_instance

theorem unitary_relevance_iff (cv : Bool) (xs : DualPart) (z : Signs) :
    URelevant cv xs z ↔
      (cv = false ∨ xs.sum % 2 = 0) ∧ badSize cv xs / 2 ≤ z.1 ∧ badSize cv xs / 2 ≤ z.2 := by
  unfold URelevant
  rw [← badSize_even_iff]
  unfold badSize
  omega

/-- The unitaries admitting any relevant signature are exactly those
remaining after the exclusion in (6.17). -/
theorem some_relevant_iff (cv : Bool) (xs : DualPart) :
    (∃ z : Signs, z.1 + z.2 = xs.sum ∧ URelevant cv xs z) ↔
      cv = false ∨ xs.sum % 2 = 0 := by
  constructor
  · rintro ⟨z,_,hz⟩
    exact ((unitary_relevance_iff ..).mp hz).1
  · intro he
    have ht := split_sum xs (required cv xs)
    change _ + badSize cv xs = xs.sum at ht
    refine ⟨(badSize cv xs/2,xs.sum-badSize cv xs/2),?_,(unitary_relevance_iff ..).mpr ⟨he,?_⟩⟩
    all_goals dsimp only; omega

/-- The rank test is exactly existence and uniqueness of the smaller
signature in (6.19), before any hypothesis of repeated bad rows. -/
theorem unitary_residual_iff (hn : z.1 + z.2 = xs.sum) (cv : Bool) :
    URelevant cv xs z ↔ ∃! w : Signs,
      w.1 + w.2 = (parityRows xs (required cv xs)).sum ∧
      2*z.1 = 2*w.1 + badSize cv xs ∧ 2*z.2 = 2*w.2 + badSize cv xs := by
  have ht := split_sum xs (required cv xs)
  change _ + badSize cv xs = xs.sum at ht
  unfold URelevant
  constructor
  · rintro ⟨he,hb⟩
    refine ⟨residual z (badSize cv xs / 2), ?_, ?_⟩
    · dsimp only [residual]; omega
    · rintro ⟨a,b⟩ h
      apply Prod.ext <;> dsimp only [residual] at h ⊢ <;> omega
  · rintro ⟨⟨a,b⟩,h,_⟩
    dsimp only at h
    omega

theorem URelevant.labels (h : URelevant cv xs z) :
    goodLabelA xs.sum (unitaryLabel cv) = unitaryLabel cv ∧
    badLabelA xs.sum (unitaryLabel cv) =
      if cv = true ∨ xs.sum % 2 = 1 then .cover else .A := by
  have he := ((unitary_relevance_iff ..).mp h).1
  cases cv <;> simp [goodLabelA,badLabelA,unitaryLabel] at he ⊢
  simp [he]

/-- The doubled-row hypothesis is stronger than evenness of the bad rank.
It allows n_b/2 to be written as |b| in (2.7). -/
theorem Split.badSize (h : Split xs (required cv xs) g b) :
    TypeA.badSize cv xs = 2 * b.sum := by
  have hs : xs.SortedGE := by rw [← h.merge]; exact glRaw_sorted ..
  rw [TypeA.badSize,h.paired.other_sum hs,(h.unique hs).2]

theorem Split.relevant_iff (h : Split xs (required cv xs) g b) (z : Signs) :
    URelevant cv xs z ↔ b.sum ≤ z.1 ∧ b.sum ≤ z.2 := by
  rw [URelevant,h.badSize]
  omega

/-- Reduction (7.15) with the earlier rank condition as the only
signature hypothesis. -/
theorem unitary_reduction (hs : xs.SortedGE) (h : Split xs (required cv xs) g b)
    (hr : URelevant cv xs z) :
    unitaryList cv xs z = unitaryList cv g (residual z (badSize cv xs / 2)) := by
  obtain ⟨ha,hb⟩ := (h.relevant_iff z).mp hr
  rw [h.badSize,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact thm_7_7_list hs h ha hb

/-- Three separate checks, in the order of (6.17)–(6.18), (2.6), then
the signature support of the remaining good part. -/
theorem unitary_support_iff (hs : xs.SortedGE) (cv : Bool) (z : Signs) :
    0 < unitaryCount cv xs z ↔
      z.1 + z.2 = xs.sum ∧ URelevant cv xs z ∧ Paired xs (required cv xs) ∧
      badSize cv xs / 2 + evenRowSum (parityRows xs (required cv xs)) ≤ min z.1 z.2 := by
  by_cases hp : Paired xs (required cv xs)
  · have h := hp.split hs
    rw [unitaryCount_positive hs h, h.relevant_iff, h.badSize, and_iff_right hp]
    omega
  · simp [unitaryCount_positive_iff hs, hp]

theorem unitary_zero_of_irrelevant (hs : xs.SortedGE) (hr : ¬ URelevant cv xs z) :
    unitaryCount cv xs z = 0 := by
  exact Nat.eq_zero_of_not_pos fun hp ↦ hr (((unitary_support_iff hs cv z).mp hp).2.1)

private theorem evenRowSum_zero_iff (hp : ∀ x ∈ g, 0 < x) :
    evenRowSum g = 0 ↔ g.length ≤ 1 := by
  match g with
  | [] | [_] => simp [evenRowSum]
  | _ :: y :: ys =>
    have hy := hp y (by simp)
    simp [evenRowSum,hy.ne']

/-- For a split partition, the rank condition suffices at every compatible
real form precisely when at most one good row remains. -/
theorem Split.all_relevant_iff (h : Split xs (required cv xs) g b)
    (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) :
    (∀ z : Signs, z.1 + z.2 = xs.sum → URelevant cv xs z → 0 < unitaryCount cv xs z) ↔
      g.length ≤ 1 := by
  rw [← evenRowSum_zero_iff (h.positive hp).1]
  constructor
  · intro ha
    let z := (b.sum,b.sum + g.sum)
    have hz : z.1 + z.2 = xs.sum := by dsimp [z]; have := h.total; omega
    have hr : URelevant cv xs z := (h.relevant_iff z).mpr ⟨le_rfl,Nat.le_add_right _ _⟩
    have := ((unitaryCount_positive hs h z).mp (ha z hz hr)).2
    dsimp only [z] at this
    omega
  · intro he z hn hr
    have := (h.relevant_iff z).mp hr
    exact (unitaryCount_positive hs h z).mpr ⟨hn,by omega⟩

/-- Include the nonsplit case and rule out vacuous universal quantification
for an odd-rank cover by requiring some relevant signature. -/
theorem all_relevant_iff (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (cv : Bool) :
    ((∃ z : Signs, z.1 + z.2 = xs.sum ∧ URelevant cv xs z) ∧
      ∀ z : Signs, z.1 + z.2 = xs.sum → URelevant cv xs z → 0 < unitaryCount cv xs z) ↔
        Paired xs (required cv xs) ∧ (parityRows xs (required cv xs)).length ≤ 1 := by
  constructor
  · rintro ⟨⟨z,hn,hr⟩,ha⟩
    have hb := ((unitary_support_iff hs cv z).mp (ha z hn hr)).2.2.1
    exact ⟨hb,((hb.split hs).all_relevant_iff hs hp).mp ha⟩
  · rintro ⟨hb,hl⟩
    refine ⟨(some_relevant_iff ..).mpr ?_, ((hb.split hs).all_relevant_iff hs hp).mpr hl⟩
    rw [← badSize_even_iff,hb.other_sum hs]
    omega

/-- At least one ordered real form has a nonempty fibre exactly when
the even-multiplicity condition of (2.6) holds. -/
theorem some_unitary_iff (hs : xs.SortedGE) (cv : Bool) :
    (∃ z : Signs, z.1 + z.2 = xs.sum ∧ URelevant cv xs z ∧ 0 < unitaryCount cv xs z) ↔
      Paired xs (required cv xs) := by
  constructor
  · rintro ⟨z,_,_,hz⟩
    exact ((unitary_support_iff hs cv z).mp hz).2.2.1
  · intro hb
    have ne (g : DualPart) : ∃ E, E ∈ signedList g := by
      induction g with
      | nil => exact ⟨[],List.mem_cons_self⟩
      | cons x xs ih =>
        obtain ⟨E,hE⟩ := ih
        rw [signedList]
        exact ⟨_, List.mem_flatMap.mpr
          ⟨0,List.mem_range.mpr (Nat.succ_pos _),List.mem_map.mpr ⟨E,hE,rfl⟩⟩⟩
    have h := hb.split hs
    obtain ⟨E,hE⟩ := ne (parityRows xs (required cv xs))
    let z := addPair E.sig (halfOther xs (required cv xs)).sum
    have hp : 0 < unitaryCount cv xs z := by
      rw [unitaryCount,unitaryList_split hs h]
      exact List.length_pos_of_mem ((fixedList_mem h.sortedG _ _).mpr
        ⟨(signedList_mem h.sortedG).mp hE,rfl⟩)
    obtain ⟨hn,hr,_⟩ := (unitary_support_iff hs cv z).mp hp
    exact ⟨z,hn,hr,hp⟩

/-- All partitions with relevant forms but no parameters on any of them. -/
theorem relevant_but_empty_iff (hs : xs.SortedGE) (cv : Bool) :
    ((∃ z : Signs, z.1 + z.2 = xs.sum ∧ URelevant cv xs z) ∧
      ∀ z : Signs, unitaryCount cv xs z = 0) ↔
    (cv = false ∨ xs.sum % 2 = 0) ∧ ¬Paired xs (required cv xs) := by
  rw [some_relevant_iff]
  apply and_congr_right'
  constructor
  · intro ha hb
    obtain ⟨z,_,_,hz⟩ := (some_unitary_iff hs cv).mpr hb
    exact hz.ne' (ha z)
  · intro hn
    exact no_split hs (mt (split_iff hs _).mp hn)

/-- Two distinct positive bad rows of the same parity give a family
where (6.17)–(6.18) allow a split real form and (2.6) fails. -/
theorem two_bad_rows {x y : ℕ} (hy : 0 < y) (hxy : y < x)
    (hx : x % 2 + cv.toNat = 1) (hy' : y % 2 + cv.toNat = 1) :
    let m := (x+y)/2
    (∀ k ∈ [x,y], 0 < k) ∧ m+m = [x,y].sum ∧ URelevant cv [x,y] (m,m) ∧
      ∀ z, unitaryCount cv [x,y] z = 0 := by
  have hs : [x,y].SortedGE := List.Pairwise.sortedGE (by simp [hxy.le])
  have he : required cv [x,y] = cv.toNat := by
    have := Bool.toNat_le cv
    simp only [required,List.sum_cons,List.sum_nil]
    omega
  have hn : x%2 ≠ required cv [x,y] := by omega
  have hm : y%2 ≠ required cv [x,y] := by omega
  have hb : ¬Paired [x,y] (required cv [x,y]) := by
    intro h
    have := h x List.mem_cons_self hn
    simp [hxy.ne] at this
  have hk : badSize cv [x,y] = x+y := by simp [badSize,other,hn,hm]
  intro m
  refine ⟨by simp [hy,hy.trans hxy],?_,?_,no_split hs (mt (split_iff hs _).mp hb)⟩
  · simp only [m,List.sum_cons,List.sum_nil]; omega
  · rw [URelevant,hk]; dsimp [m]; omega

end BMSZ.TypeA
