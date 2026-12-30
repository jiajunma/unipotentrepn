import CombUnipotent.Analytic.UnitaryPrimitiveCoefficients

/-! # Signed traces and simultaneous integral exponents -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_excess_formula (d l : ℕ) (s t : Bool) :
    chainExcess d l s t = (if d%2 = 0 then (if l < d ∧ l % 2 = 1 then -colourProduct s t else
      (0:ℤ)) else (if d < l ∧ l % 2 = 0 then colourProduct s t else (0:ℤ))) := by
  rw [uj_coefficient_difference]
  by_cases hd : d % 2 = 0
  · rw [if_pos hd]
    exact uj_even_difference d l s t hd
  · rw [if_neg hd]
    exact uj_odd_difference d l s t (by omega)

theorem uj_exponent_total (cv : Bool) {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (w : ι → ℤ)
    (hw : ∀ i, 2*w i + (cv.toNat:ℤ)*D i = signedChainSum D σ i) :
    2 * (∑ i, w i) + (cv.toNat:ℤ) * ↑(∑ i, D i) = 0 := by
  rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [hw, uj_adjoint_total]

theorem uj_exponents_exist (cv : Bool) {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    IntegralChainWeights cv D σ ↔ ∃! w : ι → ℤ, ∀ i, 2*w i + (cv.toNat:ℤ)*D i = signedChainSum D
      σ i := by
  rw [uj_unique_integer_weights]
  constructor
  · intro h
    let w : ι → ℤ := fun i ↦ Classical.choose ((h i).exists)
    have hw : ∀ i, 2 * w i + (cv.toNat : ℤ) * D i = signedChainSum D σ i :=
      fun i ↦ Classical.choose_spec ((h i).exists)
    refine ⟨w, hw, ?_⟩
    intro v hv
    funext i
    have h₁ := hw i
    have h₂ := hv i
    omega
  · rintro ⟨w, hw, _⟩ i
    refine ⟨w i, hw i, ?_⟩
    intro n hn
    have h' := hw i
    omega

theorem uj_opposite_target (d l : ℕ) (s t : Bool) :
    chainExcess d l s (!t) = -chainExcess d l s t := by
  rw [uj_excess_reversal d l s (!t), uj_coefficient_source_flip, uj_excess_reversal l d t s]
  simp

theorem uj_swap_trace {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) :
    signedChainSum D (fun i ↦ !(σ i)) i = signedChainSum D σ i := by
  simp only [signedChainSum, chainExcess, uj_exchange_signs]

theorem uj_trace_even {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) (hd : D i % 2 = 0)
    :
    signedChainSum D σ i = -(∑ j ∈ (Finset.univ.filter fun j ↦ D j < D i ∧ D j % 2 = 1),
      colourProduct (σ i) (σ j)) := by
  rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [uj_coefficient_difference, uj_even_difference _ _ _ _ hd]
  split <;> simp

theorem uj_trace_mod_two {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) :
    (2:ℤ) ∣ signedChainSum D σ i - ((↑(∑ j, min (D i) (D j)) : ℤ) - (D i:ℤ)*↑(∑ j, D j)) := by
  have h (j : ι) : (2:ℤ) ∣ chainExcess (D i) (D j) (σ i) (σ j) -
      (↑(min (D i) (D j)) - (D i:ℤ)*D j) := by
    rw [uj_coefficient_difference]
    have hp := uj_pair_parity (D i) (D j) (σ i) (σ j)
    by_cases hd : D i % 2 = 0
    · rw [if_pos hd] at hp
      rw [uj_even_difference _ _ _ _ hd]
      exact hp
    · rw [if_neg hd] at hp
      rw [uj_odd_difference _ _ _ _ (by omega)]
      exact hp
  unfold signedChainSum
  rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun j _ ↦ h j

theorem uj_trace_odd {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) (hd : D i % 2 = 1) :
    signedChainSum D σ i = (∑ j ∈ (Finset.univ.filter fun j ↦ D i < D j ∧ D j % 2 = 0),
      colourProduct (σ i) (σ j)) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [uj_coefficient_difference, uj_odd_difference _ _ _ _ hd]

theorem uj_bottom_trace {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (hD : ∀ i, 0 < D i) (i :
    ι) :
    signedChainSum D (fun j ↦ slotColour (σ j) (D j-1)) i = -signedChainSum D σ i := by
  unfold signedChainSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change chainExcess (D i) (D j) (slotColour (σ i) (D i - 1))
    (slotColour (σ j) (D j - 1)) = -chainExcess (D i) (D j) (σ i) (σ j)
  rw [uj_generator_bottom (D i) _ (hD i), uj_generator_bottom (D j) _ (hD j)]
  rw [uj_coefficient_difference, uj_coefficient_difference]
  by_cases hi : D i % 2 = 0
  · rw [uj_even_difference _ _ _ _ hi, uj_even_difference _ _ _ _ hi]
    by_cases h : D j < D i ∧ D j % 2 = 1
    · have hj : D j % 2 ≠ 0 := by
        have hl := h.2
        omega
      simp only [if_pos h, if_pos hi, if_neg hj]
      cases σ i <;> cases σ j <;> simp [colourProduct]
    · simp only [if_neg h, neg_zero]
  · have hi' : D i % 2 = 1 := by omega
    rw [uj_odd_difference _ _ _ _ hi', uj_odd_difference _ _ _ _ hi']
    by_cases h : D i < D j ∧ D j % 2 = 0
    · simp only [if_pos h, if_neg hi, if_pos h.2]
      cases σ i <;> cases σ j <;> simp [colourProduct]
    · simp only [if_neg h, neg_zero]

theorem uj_odd_dimension_impossible {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (h : (∑ i, D
    i) % 2 = 1) :
    ¬ IntegralChainWeights true D σ := by
  intro hw
  have hh : (2 : ℤ) ∣ ∑ i, (signedChainSum D σ i - (Bool.toNat true : ℤ) * D i) :=
    Finset.dvd_sum (fun i _ ↦ hw i)
  rw [Finset.sum_sub_distrib, uj_adjoint_total, ← Finset.mul_sum, ← Nat.cast_sum] at hh
  have hc : (Bool.toNat true : ℤ) = 1 := by decide
  rw [hc, one_mul] at hh
  obtain ⟨a, ha⟩ := hh
  omega

end BMSZ.Counting.Analytic
