import CombUnipotent.Analytic.UnitaryColumnCuts

/-! # Chain lengths and corners of the orbit diagram -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_canonical_columns {xs : DualPart} (hs : xs.SortedGE) :
    ChainColumns (fun i : Fin (first xs) ↦ width xs i.val) xs := by
  intro j
  symm
  rw [← Finset.card_range (xs.getD j 0)]
  apply Finset.card_bij (fun i _ ↦ i.val)
  · intro i hi
    exact Finset.mem_range.mpr ((width_iff hs i.val j).mp (Finset.mem_filter.mp hi).2)
  · intro i _ k _ he
    exact Fin.ext he
  · intro k hk
    have hw := (width_iff hs k j).mpr (Finset.mem_range.mp hk)
    have h0 : k < first xs := (width_iff hs k 0).mp (by omega)
    exact ⟨⟨k, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩

theorem uj_canonical_lengths {xs : DualPart} (hs : xs.SortedGE) (i : Fin (first xs)) :
    0 < width xs i.val := by
  exact (width_iff hs i.val 0).mpr i.isLt

theorem uj_columns_first {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D
    xs) (hD : ∀ i, 0 < D i) :
    first xs = Fintype.card ι := by
  unfold first
  rw [hc]
  have h : (Finset.univ.filter fun i ↦ 0 < D i) = Finset.univ := by
    ext i
    simp [hD i]
  rw [h, Finset.card_univ]

theorem uj_columns_unique {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D
    xs) (ys : DualPart) (hy : ChainColumns D ys) (hp : ∀ x ∈ xs, 0 < x) (hq : ∀ y ∈ ys, 0 < y) :
    xs = ys := by
  have he (j : ℕ) : xs.getD j 0 = ys.getD j 0 := (hc j).trans (hy j).symm
  have main : ∀ (xs ys : List ℕ), (∀ x ∈ xs, 0 < x) →
      (∀ y ∈ ys, 0 < y) →
      (∀ j, xs.getD j 0 = ys.getD j 0) → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys hp hq he
      cases ys with
      | nil => rfl
      | cons y ys =>
        have h0 : 0 = y := he 0
        have hpos := hq y (by simp)
        omega
    | cons x xs ih =>
      intro ys hp hq he
      cases ys with
      | nil =>
        have h0 : x = 0 := he 0
        have hpos := hp x (by simp)
        omega
      | cons y ys =>
        have h0 : x = y := he 0
        have ht : xs = ys := ih ys
          (fun a ha ↦ hp a (List.mem_cons_of_mem x ha))
          (fun b hb ↦ hq b (List.mem_cons_of_mem y hb))
          (fun j ↦ he (j + 1))
        rw [h0, ht]
  exact main xs ys hp hq he

theorem uj_length_multiplicity {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc :
    ChainColumns D xs) (d : ℕ) :
    xs.getD d 0 = xs.getD (d+1) 0 + (Finset.univ.filter fun i ↦ D i = d+1).card := by
  rw [uj_columns_sum D xs hc d, uj_columns_sum D xs hc (d+1), Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem uj_prefix_min {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D xs)
    (d : ℕ) :
    (xs.take d).sum = (∑ i, min d (D i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [uj_column_step, ih, uj_columns_sum D xs hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (uj_minimum_step d (D i)).symm

theorem uj_top_cut {xs : DualPart} (hs : xs.SortedGE) (p : ℕ) (k : ℕ) (h : first xs ≤ k) :
    ColumnParity xs p (width xs k) := by
  rw [uj_width_zero_above hs k h]
  exact uj_parity_default xs p

theorem uj_total_min {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D xs) :
    (∑ i, min xs.length (D i)) = (∑ i, D i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact min_eq_right (uj_length_bound D xs hc i)

theorem uj_width_checkpoint {ι : Type} [Fintype ι] (D : ι → ℕ) {xs : DualPart} (hs : xs.SortedGE)
    (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (p : ℕ) :
    (∀ i, ColumnParity xs p (D i)) ↔ ∀ k, ColumnParity xs p (width xs k) := by
  constructor
  · intro h k
    by_cases hk : 0 < width xs k
    · obtain ⟨i, hi⟩ := uj_jump_present D xs hc _ (uj_width_jump hs k hk)
      rw [← hi]
      exact h i
    · rw [show width xs k = 0 by omega]
      exact uj_parity_default xs p
  · intro h i
    have he := uj_jump_width hs _ (hD i) (uj_present_jump D xs hc i (hD i))
    rw [← he]
    exact h _

theorem uj_width_sum_step {xs : DualPart} (hs : xs.SortedGE) (k : ℕ) :
    (xs.take (width xs k)).sum = (xs.take (width xs (k+1))).sum + (k+1)*xs.count (k+1) := by
  rw [uj_width_prefix hs k, uj_width_prefix hs (k + 1), uj_cut_difference]

end BMSZ.Counting.Analytic
