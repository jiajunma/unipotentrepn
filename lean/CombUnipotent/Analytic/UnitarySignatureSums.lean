import CombUnipotent.Analytic.UnitaryOffsetSlots
import CombUnipotent.Analytic.UnitaryChainSignature

/-! # Signed dimensions and invariance under reindexing -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_negative_sum {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    (∑ i, (D i + (if σ i = false then 1 else 0)) / 2) = (∑ i, D i / 2) + ((oddChains D).filter
      fun i ↦ σ i = false).card := by
  rw [uj_chosen_odd_count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact uj_slot_negative (D i) (σ i)

theorem uj_odd_bound {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    ((oddChains D).filter fun i ↦ σ i = true).card ≤ (oddChains D).card := by
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem uj_positive_sum {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    (∑ i, (D i + (if σ i = true then 1 else 0)) / 2) = (∑ i, D i / 2) + ((oddChains D).filter
      fun i ↦ σ i = true).card := by
  rw [uj_chosen_odd_count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact uj_slot_positive (D i) (σ i)

theorem uj_signature_choose {ι : Type} [Fintype ι] (D : ι → ℕ) (z : Signs) (ht : z.1+z.2 = (∑ i, D
    i)) (h : Int.natAbs ((z.1:ℤ)-z.2) ≤ (oddChains D).card) :
    ∃ σ : ι → Bool, (∑ i, D i / 2) + ((oddChains D).filter fun i ↦ σ i = true).card = z.1 := by
  have h0 := (uj_signature_difference _ _ _).mp h
  obtain ⟨hl, hu⟩ := (uj_signature_range _ _ _ _ (ht.trans (uj_odd_length_total D))).mp h0
  obtain ⟨σ, hσ⟩ := uj_odd_subset D (z.1 - (∑ i, D i / 2)) (by omega)
  exact ⟨σ, by omega⟩

theorem uj_signature_interval {ι : Type} [Fintype ι] (D : ι → ℕ) (z : Signs) (ht : z.1+z.2 = (∑ i,
    D i)) :
    Int.natAbs ((z.1:ℤ)-z.2) ≤ (oddChains D).card ↔ (∑ i, D i / 2) ≤ z.1 ∧ z.1 ≤ (∑ i, D i / 2)
      + (oddChains D).card := by
  rw [uj_signature_difference]
  exact uj_signature_range _ _ _ _ (ht.trans (uj_odd_length_total D))

theorem uj_signature_reindex {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {κ : Type} [Fintype
    κ] (e : κ ≃ ι) :
    chainSignature (D ∘ e) (σ ∘ e) = chainSignature D σ := by
  apply Prod.ext
  · exact Equiv.sum_comp e (fun i ↦ (colourSlots (D i) (σ i) true).card)
  · exact Equiv.sum_comp e (fun i ↦ (colourSlots (D i) (σ i) false).card)

theorem uj_signature_total {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    (chainSignature D σ).1 + (chainSignature D σ).2 = (∑ i, D i) := by
  simp only [chainSignature]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ uj_colour_partition (D i) (σ i)

theorem uj_sum_equal_blocks {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i j : ι) (h : D i =
    D j) (hs : σ i = σ j) :
    signedChainSum D σ i = signedChainSum D σ j := by
  unfold signedChainSum
  rw [h, hs]

theorem uj_sum_reindex {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {κ : Type} [Fintype κ] (e
    : κ ≃ ι) (i : κ) :
    signedChainSum (D ∘ e) (σ ∘ e) i = signedChainSum D σ (e i) := by
  exact Equiv.sum_comp e (fun j ↦ chainExcess (D (e i)) (D j) (σ (e i)) (σ j))

end BMSZ.Counting.Analytic
