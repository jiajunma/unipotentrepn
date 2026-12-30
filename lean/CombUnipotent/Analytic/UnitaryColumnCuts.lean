import CombUnipotent.Analytic.UnitaryChainCounts

/-! # Occupied chain lengths and cuts through the sorted columns -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_column_step (xs : DualPart) (d : ℕ) :
    (xs.take (d+1)).sum = (xs.take d).sum + xs.getD d 0 := by
  induction xs generalizing d with
  | nil => simp
  | cons a xs ih =>
    cases d with
    | zero => simp
    | succ d => simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ, ih d, Nat.add_assoc]

theorem uj_columns_sum {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D xs)
    (k : ℕ) :
    xs.getD k 0 = ∑ i, if k < D i then 1 else 0 := by
  rw [hc k, Finset.card_filter]

theorem uj_cut_difference (xs : DualPart) (k : ℕ) :
    (xs.filter (fun x ↦ decide (k < x))).sum = (xs.filter (fun x ↦ decide (k+1 < x))).sum +
      (k+1)*xs.count (k+1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : a = k+1
    · subst a
      simp [ih, Nat.mul_add] <;> omega
    by_cases hb : k < a
    · have hc : k+1 < a := by omega
      simp [ha, Ne.symm ha, hb, hc, ih, Nat.add_assoc]
    · have hc : ¬ k+1 < a := by omega
      simp [ha, Ne.symm ha, hb, hc, ih]

theorem uj_jump_present {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D xs)
    (d : ℕ) (hj : xs.getD (d-1) 0 > xs.getD d 0) :
    ∃ i, D i = d := by
  by_contra! hn
  have hle : univ.filter (fun i ↦ d - 1 < D i) ⊆ univ.filter (fun i ↦ d < D i) := by
    intro i hi
    have := hn i
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega
  rw [hc, hc] at hj
  exact (not_lt_of_ge (Finset.card_le_card hle)) hj

theorem uj_jump_width {xs : DualPart} (hs : xs.SortedGE) (d : ℕ) (hd : 0 < d) (hj : xs.getD (d-1) 0
    > xs.getD d 0) :
    width xs (xs.getD d 0) = d := by
  have h0 := (width_iff hs (xs.getD d 0) (d-1)).mpr hj
  have h1 := (width_iff hs (xs.getD d 0) d).not.mpr (lt_irrefl _)
  omega

theorem uj_length_bound {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D xs)
    (i : ι) :
    D i ≤ xs.length := by
  by_contra! hn
  have hpos : 0 < (univ.filter (fun j ↦ xs.length < D j)).card :=
    Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  rw [← hc xs.length] at hpos
  simp [List.getD_eq_getElem?_getD] at hpos

theorem uj_minimum_step (d l : ℕ) :
    min (d+1) l = min d l + if d < l then 1 else 0 := by split <;> omega

theorem uj_parity_default (xs : DualPart) (p : ℕ) :
    ColumnParity xs p 0 := by
  simp [ColumnParity]

theorem uj_present_jump {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D xs)
    (i : ι) (hi : 0 < D i) :
    xs.getD (D i-1) 0 > xs.getD (D i) 0 := by
  rw [hc, hc]
  apply Finset.card_lt_card
  constructor
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    omega
  · intro h
    have h1 : i ∈ univ.filter (fun j ↦ D i - 1 < D j) :=
      mem_filter.mpr ⟨mem_univ _, by omega⟩
    have := (mem_filter.mp (h h1)).2
    omega

theorem uj_width_jump {xs : DualPart} (hs : xs.SortedGE) (k : ℕ) (hk : 0 < width xs k) :
    xs.getD (width xs k - 1) 0 > xs.getD (width xs k) 0 := by
  have h0 := (width_iff hs k (width xs k - 1)).mp (by omega)
  have h1 := (width_iff hs k (width xs k)).not.mp (lt_irrefl _)
  omega

theorem uj_width_prefix {xs : DualPart} (hs : xs.SortedGE) (k : ℕ) :
    (xs.take (width xs k)).sum = (xs.filter (fun x ↦ decide (k < x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := sorted_cons.mp hs
    by_cases h : k < x
    · simp [width_cons,h,ih hs]
    · have h0 := width_iff hs k 0
      change 0 < width xs k ↔ k < first xs at h0
      have h1 : width xs k = 0 := by omega
      have hf := ih hs
      rw [h1,List.take_zero,List.sum_nil] at hf
      simp [width_cons,h,h1,← hf]

theorem uj_width_zero_above {xs : DualPart} (hs : xs.SortedGE) (k : ℕ) (h : first xs ≤ k) :
    width xs k = 0 := by
  have h0 := width_iff hs k 0
  change 0 < width xs k ↔ k < first xs at h0
  omega

end BMSZ.Counting.Analytic
