import CombUnipotent.Analytic.UnitaryIntegerCuts
import CombUnipotent.Analytic.UnitarySignedTraces

/-! # Multiplicity and determinant formulas for individual blocks -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_colour_mod_two {ι : Type} [Fintype ι] (σ : ι → Bool) (s : Bool) (A : Finset ι) :
    (2:ℤ) ∣ (∑ j ∈ A, colourProduct s (σ j)) - A.card := by
  have h : (A.card:ℤ) = ∑ _j ∈ A, (1:ℤ) := by simp
  rw [h, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  unfold colourProduct
  split <;> omega

theorem uj_colour_signed {ι : Type} [Fintype ι] (σ : ι → Bool) (s : Bool) (A : Finset ι) :
    (∑ j ∈ A, colourProduct s (σ j)) = colourProduct s true * ((↑(A.filter fun j ↦ σ j =
      true).card : ℤ) - (↑(A.filter fun j ↦ σ j = false).card : ℤ)) := by
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases s <;> cases σ j <;> simp [colourProduct]

theorem uj_integral_empty (cv : Bool) {ι : Type} [Fintype ι] [IsEmpty ι] (D : ι → ℕ) (σ : ι → Bool)
    :
    IntegralChainWeights cv D σ := by
  intro i
  exact isEmptyElim i

theorem uj_reindexed_weight (cv : Bool) {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (w : ι →
    ℤ) (hw : ∀ i, 2*w i + (cv.toNat:ℤ)*D i = signedChainSum D σ i) {κ : Type} [Fintype κ] (e : κ ≃
    ι) (k : κ) :
    2*(w ∘ e) k + (cv.toNat:ℤ)*(D ∘ e) k = signedChainSum (D ∘ e) (σ ∘ e) k := by
  rw [uj_sum_reindex]
  exact hw (e k)

theorem uj_signed_dimension_total {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (xs : DualPart)
    (hc : ChainColumns D xs) (cv : Bool) (w : ι → ℤ) (hw : ∀ i, 2*w i + (cv.toNat:ℤ)*D i =
    signedChainSum D σ i) :
    2*(∑ i, w i) = -(cv.toNat:ℤ)*xs.sum := by
  have h := uj_exponent_total cv D σ w hw
  rw [uj_column_size D xs hc, neg_mul]
  omega

theorem uj_trace_block_multiplicities {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) :
    signedChainSum D σ i = ∑ p ∈ (Finset.univ.image (fun j ↦ (D j, σ j))), ((Finset.univ.filter
      fun j ↦ (D j, σ j) = p).card : ℤ) * chainExcess (D i) p.1 (σ i) p.2 := by
  let g : ι → ℕ × Bool := fun j ↦ (D j, σ j)
  have h : ∀ j ∈ (Finset.univ : Finset ι), g j ∈ Finset.univ.image g :=
    fun j hj ↦ Finset.mem_image_of_mem g hj
  have e := Finset.sum_fiberwise_of_maps_to' (g := g) h
    (fun p : ℕ × Bool ↦ chainExcess (D i) p.1 (σ i) p.2)
  simpa only [Finset.sum_const, nsmul_eq_mul, g, signedChainSum] using e.symm

theorem uj_trace_length_multiplicities {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) :
    signedChainSum D σ i = ∑ l ∈ Finset.univ.image D, ∑ j ∈ Finset.univ.filter (fun j ↦ D j =
      l), chainExcess (D i) l (σ i) (σ j) := by
  have h : ∀ j ∈ (Finset.univ : Finset ι), D j ∈ Finset.univ.image D := fun j hj ↦ Finset.mem_image_of_mem D hj
  unfold signedChainSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := D) h]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

theorem uj_trace_weight_unique (cv : Bool) {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (w : ι
    → ℤ) (hw : ∀ i, 2*w i + (cv.toNat:ℤ)*D i = signedChainSum D σ i) (i : ι) :
    w i = (signedChainSum D σ i - (cv.toNat:ℤ)*D i) / 2 := by exact uj_trace_at_integer cv _ _ _ (hw i)

theorem uj_trace_zero_dimension {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (hi : ∀ j, D j =
    0) (i : ι) :
    signedChainSum D σ i = 0 := by
  exact uj_tied_rows_zero D σ (fun a b ↦ (hi a).trans (hi b).symm) i

theorem uj_weight_equal_lengths (cv : Bool) {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (h :
    ∀ i j, D i = D j) :
    IntegralChainWeights cv D σ ↔ ∀ i, (cv.toNat * D i) % 2 = 0 := by
  unfold IntegralChainWeights
  apply forall_congr'
  intro i
  rw [uj_tied_rows_zero D σ h]
  cases cv <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] <;> omega

end BMSZ.Counting.Analytic
