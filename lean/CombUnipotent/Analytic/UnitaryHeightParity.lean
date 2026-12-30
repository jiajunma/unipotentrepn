import CombUnipotent.Analytic.UnitaryColumnCorners
import CombUnipotent.Analytic.UnitaryTraceArithmetic

/-! # Paired heights and the signature of the good part -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_column_size {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D xs)
    :
    xs.sum = (∑ i, D i) := by
  have h := uj_prefix_min D xs hc xs.length
  rw [List.take_length, uj_total_min D xs hc] at h
  exact h

theorem uj_column_weight_iff (xs : DualPart) (cv : Bool) (d : ℕ) :
    ColumnParity xs (required cv xs) d ↔ (2:ℤ) ∣ ((xs.take d).sum:ℤ) - ↑(d*(xs.sum+cv.toNat)) := by
  rw [uj_parity_as_divisibility]
  unfold ColumnParity
  rw [uj_mul_required]

theorem uj_columns_reindex {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc : ChainColumns D
    xs) {κ : Type} [Fintype κ] (e : κ ≃ ι) :
    ChainColumns (D ∘ e) xs := by
  intro j
  rw [uj_columns_sum D xs hc, Finset.card_filter]
  exact (Equiv.sum_comp e (fun i ↦ if j < D i then (1:ℕ) else 0)).symm

theorem uj_cut_parity {xs : DualPart} (hs : xs.SortedGE) (p : ℕ) (hp : p < 2) (k : ℕ) :
    (ColumnParity xs p (width xs k) ↔ ColumnParity xs p (width xs (k+1))) ↔ ((k+1)%2 ≠ p →
      xs.count (k+1)%2 = 0) := by
  unfold ColumnParity
  exact uj_cut_transfer _ _ _ _ (k+1) (xs.count (k+1)) p (uj_width_sum_step hs k) (width_count xs k) hp

theorem uj_heights_imply_pairing {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (p : ℕ)
    (hp2 : p < 2) (h : (∀ k, ColumnParity xs p (width xs k))) :
    Paired xs p := by
  intro k hk
  have hpos := hp k hk
  cases k with
  | zero => omega
  | succ k =>
    have e := uj_cut_transfer _ _ _ _ (k+1) (xs.count (k+1)) p (uj_width_sum_step hs k) (width_count xs k) hp2
    exact e.mp ⟨fun _ ↦ h (k+1), fun _ ↦ h k⟩

theorem uj_parity_at_all_heights {xs : DualPart} (hs : xs.SortedGE) (p : ℕ) (hp : p < 2) (h :
    Paired xs p) :
    ∀ k, ColumnParity xs p (width xs k) := by
  have aux : ∀ m k : ℕ, first xs ≤ k+m → ColumnParity xs p (width xs k) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      exact uj_top_cut hs p k (by omega)
    | succ m ih =>
      intro k hk
      have e := uj_cut_transfer _ _ _ _ (k+1) (xs.count (k+1)) p (uj_width_sum_step hs k) (width_count xs k) hp
      exact (e.mpr (h.all (k+1))).mpr (ih (k+1) (by omega))
  intro k
  exact aux (first xs) k (by omega)

theorem uj_positive_lengths_card {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc :
    ChainColumns D xs) :
    first xs = (Finset.univ.filter fun i ↦ 0 < D i).card := by
  exact hc 0

theorem uj_split_difference (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) :
    Int.natAbs (((p-b:ℕ):ℤ) - ↑(q-b:ℕ)) = Int.natAbs ((p:ℤ)-q) := by
  congr 1
  omega

theorem uj_split_dimension_bound (p q o g b : ℕ) (ht : p+q = g+2*b) (ho : o ≤ g) (h : Int.natAbs
    ((p:ℤ)-q) ≤ o) :
    b ≤ p ∧ b ≤ q := by omega

theorem uj_split_first (xs : DualPart) (p : ℕ) (g b : DualPart) (h : BMSZ.TypeA.Split xs p g b) :
    first g ≤ first xs := by
  rw [← h.merge]
  unfold first
  have h0 := glRaw_width g b 0
  have hg := width_iff h.sortedG
  have ha : (glRaw g b).SortedGE := glRaw_sorted g b
  apply le_of_not_gt
  intro he
  have hh := (hg ((glRaw g b).getD 0 0) 0).mpr he
  have hj := glRaw_width g b ((glRaw g b).getD 0 0)
  have hk := (width_iff ha ((glRaw g b).getD 0 0) 0).not.mpr (lt_irrefl _)
  omega

theorem uj_split_odd_length (xs : DualPart) (p : ℕ) (g b : DualPart) (h : BMSZ.TypeA.Split xs p g
    b) (k : ℕ) :
    width xs k % 2 = width g k % 2 := by
  rw [← h.merge, glRaw_width]
  omega

theorem uj_padded_odd_chains {xs : DualPart} (hs : xs.SortedGE) (n : ℕ) (hn : first xs ≤ n) :
    (oddChains (fun i : Fin n ↦ width xs i.val)).card = (oddChains (fun i : Fin (first xs) ↦
      width xs i.val)).card := by
  symm
  unfold oddChains
  apply Finset.card_bij (fun (i : Fin (first xs)) _ ↦
    (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin n))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ he
    have h : i.val = j.val := congrArg (fun k : Fin n ↦ k.val) he
    exact Fin.ext h
  · intro j hj
    have hw : width xs j.val % 2 = 1 := (Finset.mem_filter.mp hj).2
    have h0 : j.val < first xs := (width_iff hs j.val 0).mp (by omega)
    exact ⟨⟨j.val, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, Fin.ext rfl⟩

end BMSZ.Counting.Analytic
