import CombUnipotent.Analytic.UnitaryIntegerCuts
import CombUnipotent.Analytic.UnitarySignedTraces

/-! # The primitive parity criterion and the bad rows -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_block_exponent_iff {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (xs : DualPart) (hc
    : ChainColumns D xs) (cv : Bool) (i : ι) :
    (∃! m : ℤ, 2*m + (cv.toNat:ℤ) * D i = signedChainSum D σ i) ↔ ColumnParity xs (required cv
      xs) (D i) := by
  rw [← uj_divisible_signature]
  exact uj_weight_from_trace D σ xs hc cv i (uj_trace_mod_two D σ i)

theorem uj_finite_lemma_7_6 {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {xs : DualPart} (hs :
    xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (cv : Bool) :
    IntegralChainWeights cv D σ ↔ (∀ i, (diagram (other xs (required cv xs)) (other_sorted hs
      (required cv xs))).rowLen i % 2 = 0) := by
  have he : IntegralChainWeights cv D σ ↔ ∀ i, ColumnParity xs (required cv xs) (D i) :=
    forall_congr' fun i ↦ uj_weight_from_trace D σ xs hc cv i (uj_trace_mod_two D σ i)
  rw [he, uj_width_checkpoint D hs hc hD]
  exact uj_diagram_row_parity hs hp cv

theorem uj_finite_split_iff {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {xs : DualPart} (hs :
    xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (cv : Bool) :
    IntegralChainWeights cv D σ ↔ (∃ g b, BMSZ.TypeA.Split xs (required cv xs) g b) := by
  have he : IntegralChainWeights cv D σ ↔ ∀ i, ColumnParity xs (required cv xs) (D i) :=
    forall_congr' fun i ↦ uj_weight_from_trace D σ xs hc cv i (uj_trace_mod_two D σ i)
  rw [he, uj_width_checkpoint D hs hc hD]
  exact uj_dual_split_parity hs hp cv

theorem uj_integral_by_column_prefix {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (xs :
    DualPart) (hc : ChainColumns D xs) (cv : Bool) :
    IntegralChainWeights cv D σ ↔ ∀ i, (xs.take (D i)).sum % 2 = (D i * (xs.sum + cv.toNat)) % 2
      := by
  unfold IntegralChainWeights
  apply forall_congr'
  intro i
  rw [uj_weight_from_trace D σ xs hc cv i (uj_trace_mod_two D σ i), ColumnParity, uj_mul_required]

theorem uj_integral_column_widths {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {xs : DualPart}
    (hs : xs.SortedGE) (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (cv : Bool) :
    IntegralChainWeights cv D σ ↔ (∀ k, ColumnParity xs (required cv xs) (width xs k)) := by
  have he : IntegralChainWeights cv D σ ↔ ∀ i, ColumnParity xs (required cv xs) (D i) :=
    forall_congr' fun i ↦ uj_weight_from_trace D σ xs hc cv i (uj_trace_mod_two D σ i)
  rw [he]
  exact uj_width_checkpoint D hs hc hD _

theorem uj_integral_iff_jump {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (xs : DualPart) (hc
    : ChainColumns D xs) (cv : Bool) :
    IntegralChainWeights cv D σ ↔ (∀ i, ColumnParity xs (required cv xs) (D i)) := by
  exact forall_congr' fun i ↦ uj_weight_from_trace D σ xs hc cv i (uj_trace_mod_two D σ i)

theorem uj_sign_independent {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (τ : ι → Bool) (cv :
    Bool) :
    IntegralChainWeights cv D σ ↔ IntegralChainWeights cv D τ := by
  unfold IntegralChainWeights
  apply forall_congr'
  intro i
  have h1 := uj_trace_mod_two D σ i
  have h2 := uj_trace_mod_two D τ i
  apply uj_pair_parity_as_determinant
  omega

theorem uj_weight_cut_iff {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (xs : DualPart) (hc :
    ChainColumns D xs) (cv : Bool) (i : ι) :
    2 ∣ signedChainSum D σ i - (cv.toNat:ℤ)*D i ↔ ColumnParity xs (required cv xs) (D i) := by exact uj_weight_from_trace D σ xs hc cv i (uj_trace_mod_two D σ i)

theorem uj_weights_all_blocks {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {xs : DualPart} (hs
    : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (cv : Bool)
    :
    (∃! w : ι → ℤ, ∀ i, 2*w i + (cv.toNat:ℤ)*D i = signedChainSum D σ i) ↔ Paired xs (required
      cv xs) := by
  rw [← uj_exponents_exist]
  have he : IntegralChainWeights cv D σ ↔ ∀ i, ColumnParity xs (required cv xs) (D i) :=
    forall_congr' fun i ↦ uj_weight_from_trace D σ xs hc cv i (uj_trace_mod_two D σ i)
  rw [he, uj_width_checkpoint D hs hc hD]
  exact uj_pair_character hs hp cv

theorem unitary_paired_bad_iff {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {xs : DualPart}
    (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (cv :
    Bool) :
    IntegralChainWeights cv D σ ↔ Paired xs (required cv xs) := by
  have he : IntegralChainWeights cv D σ ↔ ∀ i, ColumnParity xs (required cv xs) (D i) :=
    forall_congr' fun i ↦ uj_weight_from_trace D σ xs hc cv i (uj_trace_mod_two D σ i)
  rw [he]
  exact uj_paired_checkpoints D hs hp hc hD _ (Nat.mod_lt _ (by decide))

end BMSZ.Counting.Analytic
