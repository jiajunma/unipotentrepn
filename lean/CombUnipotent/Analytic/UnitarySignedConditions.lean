import CombUnipotent.Analytic.UnitarySignedWidths
import CombUnipotent.Analytic.UnitaryPairedParity
import CombUnipotent.Analytic.UnitaryTraceMultiplicities

/-! # Integral exponents and prescribed signatures on the same chains -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_bottom_exponent {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (hD : ∀ i, 0 < D i)
    (cv : Bool) (w : ι → ℤ) (hw : ∀ i, 2*w i + (cv.toNat:ℤ)*D i = signedChainSum D σ i) (i : ι) :
    2*(-w i - (cv.toNat:ℤ)*D i) + (cv.toNat:ℤ)*D i = signedChainSum D (fun j ↦ slotColour (σ j)
      (D j-1)) i := by
  rw [uj_bottom_trace D σ hD i]
  have := hw i
  omega

theorem uj_bottom_signature_integral {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (hD : ∀ i, 0
    < D i) (cv : Bool) (z : Signs) :
    (chainSignature D (fun j ↦ slotColour (σ j) (D j-1)) = z ∧ IntegralChainWeights cv D (fun j
      ↦ slotColour (σ j) (D j-1))) ↔ (chainSignature D σ = z ∧ IntegralChainWeights cv D σ) := by
  rw [uj_signed_reversal, uj_sign_independent D _ σ cv]

theorem uj_canonical_block_test {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (cv :
    Bool) (σ : Fin (first xs) → Bool) :
    IntegralChainWeights cv (fun i : Fin (first xs) ↦ width xs i.val) σ ↔ Paired xs (required cv
      xs) := by
  exact unitary_paired_bad_iff _ σ hs hp (uj_canonical_columns hs) (uj_canonical_lengths hs) cv

theorem uj_column_total_exponent {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {xs : DualPart}
    (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (cv :
    Bool) (h : Paired xs (required cv xs)) :
    2 * (∑ i, (signedChainSum D σ i - (cv.toNat:ℤ)*D i) / 2) = -(cv.toNat:ℤ)*xs.sum := by
  have hw := (uj_integral_denominator cv D σ).mp ((unitary_paired_bad_iff D σ hs hp hc hD cv).mpr h)
  exact uj_signed_dimension_total D σ xs hc cv (fun i ↦ (signedChainSum D σ i - (cv.toNat:ℤ)*D i) / 2) hw

theorem uj_even_shorter_test {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) (hd : D i %
    2 = 0) (cv : Bool) :
    2 ∣ signedChainSum D σ i - (cv.toNat:ℤ)*D i ↔ (Finset.univ.filter fun j ↦ D j < D i ∧ D j %
      2 = 1).card % 2 = 0 := by
  have h := uj_colour_mod_two σ (σ i) (Finset.univ.filter fun j ↦ D j < D i ∧ D j % 2 = 1)
  rw [uj_trace_even D σ i hd]
  cases cv <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] <;> omega

theorem uj_even_signed_count {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) (hd : D i %
    2 = 0) :
    signedChainSum D σ i = -(colourProduct (σ i) true * ((↑((Finset.univ.filter fun j ↦ D j < D
      i ∧ D j % 2 = 1).filter fun j ↦ σ j = true).card : ℤ) - (↑((Finset.univ.filter fun j ↦ D j
      < D i ∧ D j % 2 = 1).filter fun j ↦ σ j = false).card : ℤ))) := by
  rw [uj_trace_even D σ i hd, uj_colour_signed σ (σ i)]

theorem uj_explicit_base_exponent {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {xs : DualPart}
    (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (cv :
    Bool) :
    Paired xs (required cv xs) ↔ (∀ i, 2 * ((signedChainSum D σ i - (cv.toNat:ℤ)*D i) / 2) +
      (cv.toNat:ℤ)*D i = signedChainSum D σ i) := by
  exact (unitary_paired_bad_iff D σ hs hp hc hD cv).symm.trans (uj_integral_denominator cv D σ)

theorem uj_odd_longer_test {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) (hd : D i % 2
    = 1) (cv : Bool) :
    2 ∣ signedChainSum D σ i - (cv.toNat:ℤ)*D i ↔ (Finset.univ.filter fun j ↦ D i < D j ∧ D j %
      2 = 0).card % 2 = cv.toNat := by
  have h := uj_colour_mod_two σ (σ i) (Finset.univ.filter fun j ↦ D i < D j ∧ D j % 2 = 0)
  rw [uj_trace_odd D σ i hd]
  cases cv <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] <;> omega

theorem uj_odd_signed_count {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) (hd : D i % 2
    = 1) :
    signedChainSum D σ i = colourProduct (σ i) true * ((↑((Finset.univ.filter fun j ↦ D i < D j
      ∧ D j % 2 = 0).filter fun j ↦ σ j = true).card : ℤ) - (↑((Finset.univ.filter fun j ↦ D i <
      D j ∧ D j % 2 = 0).filter fun j ↦ σ j = false).card : ℤ)) := by
  rw [uj_trace_odd D σ i hd, uj_colour_signed σ (σ i)]

theorem uj_signature_split_integral {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (cv :
    Bool) (z : Signs) (g b : DualPart) (h : BMSZ.TypeA.Split xs (required cv xs) g b) (ht : z.1+z.2
    = xs.sum) :
    (∃ σ, chainSignature (fun i : Fin (first xs) ↦ width xs i.val) σ = z ∧ IntegralChainWeights
      cv (fun i : Fin (first xs) ↦ width xs i.val) σ) ↔ (b.sum ≤ z.1 ∧ b.sum ≤ z.2 ∧ (∃ σ,
      chainSignature (fun i : Fin (first g) ↦ width g i.val) σ = (z.1-b.sum, z.2-b.sum))) := by
  rw [← uj_split_same_support xs (required cv xs) g b h hs z ht]
  constructor
  · rintro ⟨σ, hσ, _⟩
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ, (unitary_paired_bad_iff _ σ hs hp (uj_canonical_columns hs) (uj_canonical_lengths hs) cv).mpr h.paired⟩

theorem unitary_signed_chains_iff {ι : Type} [Fintype ι] (D : ι → ℕ) {xs : DualPart} (hs :
    xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (hc : ChainColumns D xs) (hD : ∀ i, 0 < D i) (cv : Bool) (z
    : Signs) :
    (∃ σ, chainSignature D σ = z ∧ IntegralChainWeights cv D σ) ↔ z.1+z.2=xs.sum ∧ Int.natAbs
      ((z.1:ℤ)-z.2) ≤ (oddChains D).card ∧ Paired xs (required cv xs) := by
  constructor
  · rintro ⟨σ, hsig, hw⟩
    obtain ⟨ht, hb⟩ := (uj_any_family_signature D xs hc z).mp ⟨σ, hsig⟩
    exact ⟨ht, hb, (unitary_paired_bad_iff D σ hs hp hc hD cv).mp hw⟩
  · rintro ⟨ht, hb, hpair⟩
    obtain ⟨σ, hsig⟩ := (uj_any_family_signature D xs hc z).mpr ⟨ht, hb⟩
    exact ⟨σ, hsig, (unitary_paired_bad_iff D σ hs hp hc hD cv).mpr hpair⟩

theorem unitary_signed_widths_iff {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (cv :
    Bool) (z : Signs) :
    (∃ σ, chainSignature (fun i : Fin (first xs) ↦ width xs i.val) σ = z ∧ IntegralChainWeights
      cv (fun i : Fin (first xs) ↦ width xs i.val) σ) ↔ z.1+z.2=xs.sum ∧ Int.natAbs
      ((z.1:ℤ)-z.2) ≤ (oddChains (fun i : Fin (first xs) ↦ width xs i.val)).card ∧ Paired xs
      (required cv xs) := by
  constructor
  · rintro ⟨σ, hsig, hw⟩
    obtain ⟨ht, hb⟩ := (uj_width_signature_iff hs z).mp ⟨σ, hsig⟩
    exact ⟨ht, hb, (unitary_paired_bad_iff _ σ hs hp (uj_canonical_columns hs) (uj_canonical_lengths hs) cv).mp hw⟩
  · rintro ⟨ht, hb, hpair⟩
    obtain ⟨σ, hsig⟩ := (uj_width_signature_iff hs z).mpr ⟨ht, hb⟩
    exact ⟨σ, hsig, (unitary_paired_bad_iff _ σ hs hp (uj_canonical_columns hs) (uj_canonical_lengths hs) cv).mpr hpair⟩

end BMSZ.Counting.Analytic
