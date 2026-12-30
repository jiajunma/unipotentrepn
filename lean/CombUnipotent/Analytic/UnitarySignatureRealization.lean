import CombUnipotent.Analytic.UnitaryCoefficientCounts
import CombUnipotent.Analytic.UnitarySignatureSums

/-! # Signs at the two ends and the signature coordinates -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_chosen_negative {ι : Type} [Fintype ι] (D : ι → ℕ) (z : Signs) (ht : z.1+z.2 = (∑ i, D
    i)) (h : Int.natAbs ((z.1:ℤ)-z.2) ≤ (oddChains D).card) :
    ∃ σ : ι → Bool, (∑ i, D i / 2) + ((oddChains D).filter fun i ↦ σ i = true).card = z.1 ∧ (∑
      i, D i / 2) + ((oddChains D).filter fun i ↦ σ i = false).card = z.2 := by
  obtain ⟨σ, he⟩ := uj_signature_choose D z ht h
  have h1 := uj_odd_sign_split D σ
  have h2 := uj_odd_length_total D
  exact ⟨σ, he, by omega⟩

theorem uj_even_rows_balance {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (he : ∀ i, D i % 2 =
    0) :
    (chainSignature D σ).1 = (chainSignature D σ).2 := by
  simp only [chainSignature, uj_colour_card]
  apply Finset.sum_congr rfl
  intro i _
  have := he i
  cases σ i <;> simp <;> omega

theorem uj_signature_bound_of_first {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (he :
    (chainSignature D σ).1 = (∑ i, D i / 2) + ((oddChains D).filter fun i ↦ σ i = true).card) :
    Int.natAbs (((chainSignature D σ).1:ℤ)-(chainSignature D σ).2) ≤ (oddChains D).card := by
  apply (uj_signature_interval D (chainSignature D σ) (uj_signature_total D σ)).mpr
  have h := uj_odd_bound D σ
  omega

theorem uj_signature_lower_bound {ι : Type} [Fintype ι] (D : ι → ℕ) (z : Signs) (ht : z.1+z.2 = (∑
    i, D i)) :
    Int.natAbs ((z.1:ℤ)-z.2) ≤ (oddChains D).card ↔ (∑ i, D i / 2) ≤ min z.1 z.2 := by
  exact uj_signature_support _ _ _ _ (ht.trans (uj_odd_length_total D))

theorem uj_signature_second {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (z : Signs) (ht :
    z.1+z.2 = (∑ i, D i)) (h : (chainSignature D σ).1 = z.1) :
    chainSignature D σ = z := by
  have hh := uj_signature_total D σ
  exact Prod.ext h (by omega)

theorem uj_signed_generator {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (hD : ∀ i, 0 < D i) :
    (fun i ↦ slotColour (slotColour (σ i) (D i - 1)) (D i - 1)) = σ := by
  funext i
  rw [uj_generator_bottom (D i) (σ i) (hD i)]
  rw [uj_generator_bottom (D i) _ (hD i)]
  by_cases h : D i % 2 = 0 <;> simp [h]

theorem uj_signed_negative {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    (chainSignature D σ).2 = (∑ i, D i / 2) + ((oddChains D).filter fun i ↦ σ i = false).card := by
  simp only [chainSignature, uj_colour_card]
  exact uj_negative_sum D σ

theorem uj_signed_odd_difference {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    ((chainSignature D σ).1:ℤ) - (chainSignature D σ).2 = (((oddChains D).filter fun i ↦ σ i =
      true).card:ℤ) - ((oddChains D).filter fun i ↦ σ i = false).card := by
  have hpos := uj_positive_sum D σ
  have hneg := uj_negative_sum D σ
  simp only [chainSignature, uj_colour_card]
  omega

theorem uj_signed_positive {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    (chainSignature D σ).1 = (∑ i, D i / 2) + ((oddChains D).filter fun i ↦ σ i = true).card := by
  simp only [chainSignature, uj_colour_card]
  exact uj_positive_sum D σ

theorem uj_signed_reversal {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    chainSignature D (fun i ↦ slotColour (σ i) (D i - 1)) = chainSignature D σ := by
  simp only [chainSignature, uj_reverse_colours]

end BMSZ.Counting.Analytic
