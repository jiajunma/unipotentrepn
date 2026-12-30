import CombUnipotent.Analytic.UnitaryHeightParity

/-! # Column tests for the determinant correction -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_column_sums_reindex {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc :
    ChainColumns D xs) (d : ℕ) {κ : Type} [Fintype κ] (e : κ ≃ ι) :
    (∑ i, min d (D (e i))) = (xs.take d).sum := by
  rw [uj_prefix_min D xs hc d]
  exact Equiv.sum_comp e (fun i ↦ min d (D i))

theorem uj_determinant_even {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (h : ∀ k,
    ColumnParity xs (required true xs) (width xs k)) :
    xs.sum % 2 = 0 := by
  have h1 := uj_heights_imply_pairing hs hp _ (show required true xs < 2 from Nat.mod_lt _ (by decide)) h
  by_contra hn
  exact BMSZ.TypeA.cover_odd hs (by omega) h1

theorem uj_diagram_row_parity {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (cv : Bool)
    :
    (∀ k, ColumnParity xs (required cv xs) (width xs k)) ↔ (∀ i, (diagram (other xs (required cv
      xs)) (other_sorted hs (required cv xs))).rowLen i % 2 = 0) := by
  rw [BMSZ.TypeA.lemma_7_6 hs hp]
  have h : required cv xs < 2 := Nat.mod_lt _ (by decide)
  exact ⟨uj_heights_imply_pairing hs hp _ h, uj_parity_at_all_heights hs _ h⟩

theorem uj_dual_split_parity {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (cv : Bool)
    :
    (∀ k, ColumnParity xs (required cv xs) (width xs k)) ↔ (∃ g b, BMSZ.TypeA.Split xs (required
      cv xs) g b) := by
  rw [BMSZ.TypeA.split_iff hs]
  have h : required cv xs < 2 := Nat.mod_lt _ (by decide)
  exact ⟨uj_heights_imply_pairing hs hp _ h, uj_parity_at_all_heights hs _ h⟩

theorem uj_integral_denominator (cv : Bool) {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    IntegralChainWeights cv D σ ↔ (∀ i, 2 * ((signedChainSum D σ i - (cv.toNat:ℤ)*D i) / 2) +
      (cv.toNat:ℤ)*D i = signedChainSum D σ i) := by
  unfold IntegralChainWeights
  apply forall_congr'
  intro i
  omega

theorem uj_pair_character {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (cv : Bool) :
    (∀ k, ColumnParity xs (required cv xs) (width xs k)) ↔ Paired xs (required cv xs) := by
  have h : required cv xs < 2 := Nat.mod_lt _ (by decide)
  exact ⟨uj_heights_imply_pairing hs hp _ h, uj_parity_at_all_heights hs _ h⟩

theorem uj_pair_parity_as_determinant (S T : ℤ) (e d : ℕ) (h : (2:ℤ) ∣ S-T) :
    ((2:ℤ) ∣ S-(e:ℤ)*d) ↔ (2:ℤ) ∣ T-(e:ℤ)*d := by
  omega

theorem uj_paired_checkpoints {ι : Type} [Fintype ι] (D : ι → ℕ) {xs : DualPart} (hs : xs.SortedGE)
    (hp : ∀ x ∈ xs, 0 < x) (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (p : ℕ) (hp2 : p < 2) :
    (∀ i, ColumnParity xs p (D i)) ↔ Paired xs p := by
  rw [uj_width_checkpoint D hs hc hD p]
  exact ⟨uj_heights_imply_pairing hs hp p hp2, uj_parity_at_all_heights hs p hp2⟩

theorem uj_trace_at_integer (cv : Bool) (d : ℕ) (T m : ℤ) (h : 2*m+(cv.toNat:ℤ)*d = T) :
    m = (T - (cv.toNat:ℤ)*d) / 2 := by omega

theorem uj_weight_from_trace {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (xs : DualPart) (hc
    : ChainColumns D xs) (cv : Bool) (i : ι) (ht : (2:ℤ) ∣ signedChainSum D σ i - ((↑(∑ j, min (D
    i) (D j)) : ℤ) - (D i:ℤ)*↑(∑ j, D j))) :
    2 ∣ signedChainSum D σ i - (cv.toNat:ℤ)*D i ↔ ColumnParity xs (required cv xs) (D i) := by
  rw [uj_cancel_correction _ _ _ _ _ ht, uj_column_weight_iff, uj_prefix_min D xs hc, uj_column_size D xs hc]

theorem uj_width_maps {ι : Type} [Fintype ι] (D : ι → ℕ) {xs : DualPart} (hs : xs.SortedGE) (hc :
    ChainColumns D xs) (i : ι) (hi : 0 < D i) :
    (diagram xs hs).rowLen ((diagram xs hs).colLen (D i)) = D i := by
  rw [row_diagram, column_diagram]
  exact uj_jump_width hs _ hi (uj_present_jump D xs hc i hi)

end BMSZ.Counting.Analytic
