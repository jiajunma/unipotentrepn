import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Separate a multiplicity-one orbit in an invariant multiset

Choose one representative of each remaining orbit in the support.
Sum over the disjoint orbits using the common multiplicity in each.
-/

open scoped Classical

namespace BMSZ.Counting.Continuation.AV

theorem orbit_sum_partition {L M : Type} [DecidableEq L] [AddCommMonoid M]
    (o : L → Finset L) (hs : ∀ i, i ∈ o i) (he : ∀ i j, j ∈ o i → o i = o j)
    (s : Multiset L) (hc : ∀ i j, j ∈ o i → s.count i = s.count j)
    (δ : L) (hd : s.count δ = 1) (v : L → M) :
    ∃ t : Finset L, (∀ i ∈ t, i ∈ s ∧ i ∉ o δ) ∧
      (s.map v).sum = (∑ i ∈ o δ, v i) + ∑ i ∈ t, s.count i • ∑ j ∈ o i, v j := by
  have reps (u : Finset L) :
      ∃ t : Finset L, t ⊆ u ∧ (∀ i ∈ u, ∃ j ∈ t, o i = o j) ∧
        (∀ i ∈ t, ∀ j ∈ t, o i = o j → i = j) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | @insert i u _ ih =>
      obtain ⟨t, htu, hcover, hinj⟩ := ih
      by_cases hi : ∃ j ∈ t, o i = o j
      · refine ⟨t, fun j hj => Finset.mem_insert_of_mem (htu hj), ?_, hinj⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hcover j hj
      · refine ⟨insert i t, Finset.insert_subset_insert i htu, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact ⟨_, Finset.mem_insert_self _ _, rfl⟩
          · obtain ⟨k, hk, h⟩ := hcover j hj
            exact ⟨k, Finset.mem_insert_of_mem hk, h⟩
        · intro j hj k hk h
          rcases Finset.mem_insert.mp hj with hj | hj <;>
            rcases Finset.mem_insert.mp hk with hk | hk
          · exact hj.trans hk.symm
          · exact (hi ⟨k, hk, (congrArg o hj).symm.trans h⟩).elim
          · exact (hi ⟨j, hj, (congrArg o hk).symm.trans h.symm⟩).elim
          · exact hinj j hj k hk h
  let u := s.toFinset \ o δ
  obtain ⟨t, htu, hcover, hinj⟩ := reps u
  have ht (i : L) (hi : i ∈ t) : i ∈ s ∧ i ∉ o δ := by
    obtain ⟨hi', hiδ⟩ := Finset.mem_sdiff.mp (htu hi)
    exact ⟨Multiset.mem_toFinset.mp hi', hiδ⟩
  have hpair : Set.PairwiseDisjoint (↑t) o := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    exact hij (hinj i hi j hj ((he i k hki).trans (he j k hkj).symm))
  have hdisj : Disjoint (o δ) (t.biUnion o) := by
    apply Finset.disjoint_left.mpr
    intro k hkδ hk
    obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.mp hk
    apply (ht i hi).2
    rw [he δ k hkδ, ← he i k hki]
    exact hs i
  have hsupport : s.toFinset = o δ ∪ t.biUnion o := by
    ext k
    constructor
    · intro hk
      by_cases hkδ : k ∈ o δ
      · exact Finset.mem_union.mpr (.inl hkδ)
      · obtain ⟨i, hi, hki⟩ := hcover k (Finset.mem_sdiff.mpr ⟨hk, hkδ⟩)
        exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
          ⟨i, hi, hki ▸ hs k⟩))
    · intro hk
      apply Multiset.mem_toFinset.mpr
      apply Multiset.count_pos.mp
      rcases Finset.mem_union.mp hk with hk | hk
      · rw [← hc δ k hk, hd]
        exact Nat.zero_lt_one
      · obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.mp hk
        rw [← hc i k hki]
        exact Multiset.count_pos.mpr (ht i hi).1
  have hsum (n : ℕ) (a : Finset L) :
      (∑ j ∈ a, n • v j) = n • ∑ j ∈ a, v j := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert j a hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, nsmul_add]
  refine ⟨t, ht, ?_⟩
  rw [Finset.sum_multiset_map_count, hsupport, Finset.sum_union hdisj,
    Finset.sum_biUnion hpair]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← hc δ i hi, hd, one_nsmul]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hc i j hj]

end BMSZ.Counting.Continuation.AV
