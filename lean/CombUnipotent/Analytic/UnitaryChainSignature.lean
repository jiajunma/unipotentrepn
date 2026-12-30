import CombUnipotent.Analytic.UnitaryChainCounts

/-! # Counting positive and negative slots on signed Jordan strings -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_chosen_odd_count {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (t : Bool) :
    ((oddChains D).filter fun i ↦ σ i = t).card = ∑ i, if D i%2 = 1 ∧ σ i = t then 1 else 0 := by
  rw [oddChains, Finset.filter_filter, Finset.card_filter]

theorem uj_odd_length_total {ι : Type} [Fintype ι] (D : ι → ℕ) :
    (∑ i, D i) = 2 * (∑ i, D i / 2) + (oddChains D).card := by
  rw [oddChains, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

theorem uj_odd_sign_split {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    ((oddChains D).filter fun i ↦ σ i = true).card + ((oddChains D).filter fun i ↦ σ i =
      false).card = (oddChains D).card := by
  simpa using (Finset.card_filter_add_card_filter_not (s := oddChains D) (fun i ↦ σ i = true))

theorem uj_odd_subset {ι : Type} [Fintype ι] (D : ι → ℕ) (m : ℕ) (h : m ≤ (oddChains D).card) :
    ∃ σ : ι → Bool, ((oddChains D).filter fun i ↦ σ i = true).card = m := by
  classical
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq h
  refine ⟨fun i ↦ decide (i ∈ T), ?_⟩
  have he : (oddChains D).filter (fun i ↦ decide (i ∈ T) = true) = T := by
    ext i
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp (fun hi ↦ hT hi)
  rw [he, ht]

theorem uj_signature_difference (p q o : ℕ) :
    Int.natAbs ((p:ℤ)-q) ≤ o ↔ p ≤ q+o ∧ q ≤ p+o := by omega

theorem uj_signature_range (e o p q : ℕ) (ht : p+q = 2*e+o) :
    (p ≤ q+o ∧ q ≤ p+o) ↔ e ≤ p ∧ p ≤ e+o := by
  omega

theorem uj_signature_support (p q e o : ℕ) (ht : p+q = 2*e+o) :
    Int.natAbs ((p:ℤ)-q) ≤ o ↔ e ≤ min p q := by
  omega

theorem uj_slot_negative (d : ℕ) (s : Bool) :
    (d + (if s = false then 1 else 0)) / 2 = d / 2 + if d%2 = 1 ∧ s = false then 1 else 0 := by
  cases s <;> simp <;> split_ifs <;> omega

theorem uj_slot_positive (d : ℕ) (s : Bool) :
    (d + (if s = true then 1 else 0)) / 2 = d / 2 + if d%2 = 1 ∧ s = true then 1 else 0 := by
  cases s <;> simp <;> split_ifs <;> omega

theorem uj_signature_swap {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    chainSignature D (fun i ↦ !(σ i)) = Prod.swap (chainSignature D σ) := by
  have he (d : ℕ) (s t : Bool) : colourSlots d (!s) t = colourSlots d s (!t) := by
    ext k
    simp only [colourSlots, Finset.mem_filter]
    by_cases h : k % 2 = 0 <;> cases s <;> cases t <;> simp [slotColour, h]
  unfold chainSignature
  simp only [he, Bool.not_true, Bool.not_false, Prod.swap_prod_mk]

end BMSZ.Counting.Analytic
