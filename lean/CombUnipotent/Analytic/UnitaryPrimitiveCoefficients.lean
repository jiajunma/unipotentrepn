import CombUnipotent.Analytic.UnitaryCoefficientCounts
import CombUnipotent.Analytic.UnitarySignatureSums
import CombUnipotent.Analytic.UnitaryTraceArithmetic

/-! # The trace differences and corrected exponents -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_adjoint_total {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    (∑ i, signedChainSum D σ i) = 0 := by
  unfold signedChainSum chainExcess
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ ((chainOffsets (D j) (D i) (σ j) (σ i)).card : ℤ))]
  exact sub_self _

theorem uj_coefficient_complement (d l : ℕ) (s t : Bool) :
    (chainOffsets d l s t).card + (chainOffsets d l (!s) t).card = min d l := by
  rw [← Finset.card_union_of_disjoint (uj_offgrade_disjoint d l s t), uj_offgrade_union, Nat.card_Ico]
  omega

theorem uj_coefficient_difference (d l : ℕ) (s t : Bool) :
    chainExcess d l s t = (((d + (if s = t then 1 else 0)) / 2 : ℕ) : ℤ) - ((((d-l) + (if s = t
      then 1 else 0)) / 2 : ℕ) : ℤ) - ((((l + (if s = t then 1 else 0)) / 2 : ℕ) : ℤ) - ((((l-d)
      + (if s = t then 1 else 0)) / 2 : ℕ) : ℤ)) := by
  have h1 := uj_offset_card d l s t
  have h2 := uj_offset_card l d t s
  rw [uj_colour_symmetric (l-d) t s, uj_colour_symmetric l t s] at h1
  rw [uj_colour_card, uj_colour_card] at h1 h2
  unfold chainExcess
  omega

theorem uj_coefficient_source_flip (d l : ℕ) (s t : Bool) :
    chainExcess d l (!s) t = -chainExcess d l s t := by
  have h (a b : ℕ) (u v : Bool) : (chainOffsets a b u v).card + (chainOffsets a b (!u) v).card = min a b := by
    rw [← Finset.card_union_of_disjoint (uj_offgrade_disjoint a b u v), uj_offgrade_union, Nat.card_Ico]
    omega
  have h1 := h d l s t
  have h2 := h l d t s
  rw [min_comm l d] at h2
  have he : chainOffsets l d t (!s) = chainOffsets l d (!t) s := by
    ext k
    rw [uj_offsets_mem, uj_offsets_mem, uj_slot_opposite]
    cases t <;> cases slotColour s k <;> simp
  unfold chainExcess
  rw [he]
  omega

theorem uj_excess_of_nested (d l : ℕ) (s t : Bool) (hl : l ≤ d) :
    (chainExcess d l s t) = ((chainOffsets l d t s).card:ℤ) - (colourSlots l s t).card := by
  unfold chainExcess
  rw [uj_full_target d l s t hl, uj_colour_symmetric l t s]

theorem uj_exchange_signs (d l : ℕ) (s t : Bool) :
    chainOffsets d l (!s) (!t) = chainOffsets d l s t := by
  ext k
  rw [uj_offsets_mem, uj_offsets_mem, uj_slot_opposite]
  simp

theorem uj_row_trace_reversal {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) :
    signedChainSum D σ i = -(∑ j, chainExcess (D j) (D i) (σ j) (σ i)) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ uj_excess_reversal (D i) (D j) (σ i) (σ j)

theorem uj_tied_rows_zero {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (h : ∀ i j, D i = D j)
    (i : ι) :
    signedChainSum D σ i = 0 := by
  unfold signedChainSum
  apply Finset.sum_eq_zero
  intro j _
  rw [h j i, uj_equal_length_excess]

theorem uj_unique_integer_weights (cv : Bool) {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) :
    IntegralChainWeights cv D σ ↔ ∀ i, ∃! m : ℤ, 2*m + (cv.toNat:ℤ)*D i = signedChainSum D σ i
      := by
  unfold IntegralChainWeights
  exact forall_congr' fun i ↦ uj_divisible_signature (D i) cv (signedChainSum D σ i)

theorem uj_weights_equal_blocks (cv : Bool) {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (w :
    ι → ℤ) (hw : ∀ i, 2*w i + (cv.toNat:ℤ)*D i = signedChainSum D σ i) (i j : ι) (h : D i = D j)
    (hs : σ i = σ j) :
    w i = w j := by
  have ha := hw i
  have hb := hw j
  rw [uj_sum_equal_blocks D σ i j h hs, h] at ha
  omega

theorem uj_integral_reindex (cv : Bool) {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) {κ :
    Type} [Fintype κ] (e : κ ≃ ι) :
    IntegralChainWeights cv (D ∘ e) (σ ∘ e) ↔ IntegralChainWeights cv D σ := by
  unfold IntegralChainWeights
  simp only [uj_sum_reindex, Function.comp_apply]
  constructor
  · intro h i
    obtain ⟨k, rfl⟩ := e.surjective i
    exact h k
  · intro h i
    exact h (e i)

end BMSZ.Counting.Analytic
