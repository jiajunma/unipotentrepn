import CombUnipotent.Analytic.UnitarySignatureRealization
import CombUnipotent.Analytic.UnitaryHeightParity

/-! # The signature criterion and the doubled bad part -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_odd_support {ι : Type} [Fintype ι] (D : ι → ℕ) :
    (oddChains D).card ≤ (∑ i, D i) := by
  have h := uj_odd_length_total D
  omega

theorem uj_odd_width_total {xs : DualPart} (hs : xs.SortedGE) :
    (oddChains (fun i : Fin (first xs) ↦ width xs i.val)).card ≤ xs.sum := by
  have h := uj_odd_length_total (fun i : Fin (first xs) ↦ width xs i.val)
  have e := uj_column_size _ xs (uj_canonical_columns hs)
  omega

theorem uj_same_even_generators {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (τ : ι → Bool)
    (he : ∀ i, D i % 2 = 1 → σ i = τ i) :
    chainSignature D σ = chainSignature D τ := by
  have hh : (oddChains D).filter (fun i ↦ σ i = true) = (oddChains D).filter (fun i ↦ τ i = true) := by
    ext i
    by_cases h : D i % 2 = 1
    · simp [he i h]
    · simp [oddChains, h]
  apply uj_signature_second D σ _ (uj_signature_total D τ)
  rw [uj_signed_positive, uj_signed_positive, hh]

theorem uj_signature_coordinate_iff {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (z : Signs) :
    chainSignature D σ = z ↔ z.1+z.2 = (∑ i, D i) ∧ z.1 = (∑ i, D i / 2) + ((oddChains D).filter
      fun i ↦ σ i = true).card := by
  constructor
  · rintro rfl
    exact ⟨uj_signature_total D σ, uj_signed_positive D σ⟩
  · rintro ⟨ht, h⟩
    exact uj_signature_second D σ z ht ((uj_signed_positive D σ).trans h.symm)

theorem uj_signature_descends (z : Signs) (o g b : ℕ) (ht : z.1+z.2 = g + 2*b) (ho : o ≤ g) :
    Int.natAbs ((z.1:ℤ)-z.2) ≤ o ↔ b ≤ z.1 ∧ b ≤ z.2 ∧ (z.1-b)+(z.2-b)=g ∧ Int.natAbs
      (((z.1-b:ℕ):ℤ) - ↑(z.2-b:ℕ)) ≤ o := by
  constructor
  · intro h
    obtain ⟨hp, hq⟩ := uj_split_dimension_bound z.1 z.2 o g b ht ho h
    refine ⟨hp, hq, ?_, ?_⟩
    · omega
    · rw [uj_split_difference z.1 z.2 b hp hq]
      exact h
  · rintro ⟨hp, hq, _, h⟩
    rwa [uj_split_difference z.1 z.2 b hp hq] at h

theorem uj_signature_swap_exists {ι : Type} [Fintype ι] (D : ι → ℕ) (z : Signs) :
    (∃ σ : ι → Bool, chainSignature D σ = z) ↔ (∃ σ : ι → Bool, chainSignature D σ = z.swap) := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨fun i ↦ !(σ i), by rw [uj_signature_swap, h]⟩
  · rintro ⟨σ, h⟩
    exact ⟨fun i ↦ !(σ i), by rw [uj_signature_swap, h, Prod.swap_swap]⟩

theorem uj_signed_odd_selection {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (z : Signs) (ht :
    z.1+z.2 = (∑ i, D i)) :
    chainSignature D σ = z ↔ (2:ℤ)*↑((oddChains D).filter fun i ↦ σ i = true).card =
      (↑(oddChains D).card : ℤ) + ((z.1:ℤ)-z.2) := by
  have h := uj_odd_sign_split D σ
  have e := uj_signed_odd_difference D σ
  have s := uj_signature_total D σ
  constructor
  · intro ha
    rw [← ha]
    omega
  · intro ha
    exact Prod.ext (by omega) (by omega)

theorem uj_true_odd_count {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    (2:ℤ)*↑((oddChains D).filter fun i ↦ σ i = true).card = (↑(oddChains D).card : ℤ) +
      (↑(chainSignature D σ).1 - ↑(chainSignature D σ).2) := by
  have h := uj_odd_sign_split D σ
  have e := uj_signed_odd_difference D σ
  omega

theorem uj_width_total {xs : DualPart} (hs : xs.SortedGE) :
    (∑ i : Fin (first xs), width xs i.val) = xs.sum := by
  exact (uj_column_size _ xs (uj_canonical_columns hs)).symm

theorem unitary_signature_iff {ι : Type} [Fintype ι] (D : ι → ℕ) (z : Signs) :
    (∃ σ : ι → Bool, chainSignature D σ = z) ↔ z.1+z.2 = (∑ i, D i) ∧ Int.natAbs ((z.1:ℤ)-z.2) ≤
      (oddChains D).card := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨uj_signature_total D σ, uj_signature_bound_of_first D σ (uj_signed_positive D σ)⟩
  · rintro ⟨ht, h⟩
    obtain ⟨σ, hp⟩ := uj_signature_choose D z ht h
    exact ⟨σ, uj_signature_second D σ z ht ((uj_signed_positive D σ).trans hp)⟩

end BMSZ.Counting.Analytic
