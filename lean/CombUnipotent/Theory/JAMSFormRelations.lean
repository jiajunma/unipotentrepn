import CombUnipotent.Theory.JAMSFormCalculations

/-! # The highest diagonal and the correction on the antidiagonal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem form_scalar_nonnegative_iff {f : Family} {n : ℕ} (l : List ℤ) :
    0 ≤ (formScalar f n l).re ↔ (∑ i : Fin (n / 2), (f.twiceRho n i.val) ^ 2 : ℤ) ≤ (∑ i : Fin
      (n / 2), (l.getD i.val 0) ^ 2 : ℤ) := by
  rw [form_scalar_real, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul, sub_nonneg]
  exact Int.cast_le

theorem ordered_quadratic_expression {f : Family} {n : ℕ} (hc : classicalSize f n) :
    formQuadratic hc = (∑ i, ι ℂ (projectedUnit hc i i) * ι ℂ (projectedUnit hc i i)) + ∑ i, ∑
      j, if i < j then ι ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc j i) + ι ℂ
      (projectedUnit hc j i) * ι ℂ (projectedUnit hc i j) else 0 := by
  exact upper_triangle_sum (fun i j : Fin n ↦ ι ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc j i))

theorem projected_diagonal_relation {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl
    : l.length = n / 2) (i : Fin n) :
    ι ℂ (projectedUnit hc i i) - algebraMap ℂ (f.U n) (projectedShift f n l i) ∈ f.verma n l := by
  apply Submodule.subset_span
  refine ⟨projectedUnit hc i i, ?_, ?_⟩
  · intro a b hab
    exact projected_upper (i := i) (j := i) hc le_rfl a b hab
  · rw [projected_diagonal_weight hc hl i]

theorem projected_raising_relation {f : Family} {n : ℕ} (hc : classicalSize f n) (l : List ℤ) {i j
    : Fin n} (hij : i < j) :
    ι ℂ (projectedUnit hc i j) ∈ f.verma n l := by
  apply Submodule.subset_span
  refine ⟨projectedUnit hc i j, projected_upper hc hij.le, ?_⟩
  rw [projected_raising_weight hc l hij, map_zero, sub_zero]

theorem projected_square_coordinates {f : Family} {n : ℕ} (l : List ℤ) :
    2 * (∑ i : Fin n, if i.val < n / 2 then projectedShift f n l i ^ 2 + (f.twiceRho n i.val :
      ℂ) * projectedShift f n l i else 0) = formScalar f n l := by
  let u : ℕ → ℂ := fun k ↦ ((((l.getD k 0) ^ 2 : ℤ) : ℂ) - (((f.twiceRho n k) ^ 2 : ℤ) : ℂ)) / 2
  calc
    2 * (∑ i : Fin n, if i.val < n / 2 then projectedShift f n l i ^ 2 + (f.twiceRho n i.val : ℂ) * projectedShift f n l i else 0) =
        ∑ i : Fin n, if i.val < n / 2 then u i.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < n / 2
      · rw [if_pos hi, if_pos hi, projected_shift_first l hi]
        exact shifted_double_square _ _
      · simp [hi]
    _ = formScalar f n l := by
      rw [first_half_sum (n := n) u]
      unfold u formScalar
      rw [Int.cast_sum, Int.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem reflected_diagonal_squares {n : ℕ} (μ : Fin n → ℂ) (hμ : ∀ i, μ i.rev = -μ i) :
    (∑ i, μ i ^ 2) = 2 * ∑ i, if i.val < n / 2 then μ i ^ 2 else 0 := by
  refine sum_reflected_halves (fun i ↦ μ i ^ 2) ?_ ?_
  · intro i
    rw [hμ i, neg_sq]
  · intro i hi
    have h := hμ i
    rw [← hi] at h
    have h2 : (2 : ℂ) * μ i = 0 := by
      rw [two_mul, ← sub_neg_eq_add]
      exact sub_eq_zero.mpr h
    have hz : μ i = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [hz]

theorem reflected_linear_sum {n : ℕ} (μ : Fin n → ℂ) (hμ : ∀ i, μ i.rev = -μ i) :
    (∑ i : Fin n, (Family.linear.twiceRho n i.val : ℂ) * μ i) = 2 * ∑ i, if i.val < n / 2 then
      (Family.linear.twiceRho n i.val : ℂ) * μ i else 0 := by
  apply sum_reflected_halves (fun i : Fin n ↦ (Family.linear.twiceRho n i.val : ℂ) * μ i)
  · intro i
    rw [linear_rho_reflection i, hμ i, neg_mul_neg]
  · intro i hi
    have hz : Family.linear.twiceRho n i.val = 0 := by
      have hv := congrArg Fin.val hi
      rw [Fin.val_rev] at hv
      simp only [twiceRho]
      omega
    rw [hz, Int.cast_zero, zero_mul]

theorem reflected_off_split {f : Family} {n : ℕ} (μ : Fin n → ℂ) :
    (∑ i, ∑ j, if i < j then oppositeFactor f i j * (μ i - μ j) else 0) = (∑ i : Fin n,
      (Family.linear.twiceRho n i.val : ℂ) * μ i) - ∑ i, if i < i.rev then formSymmetry f * (μ i
      - μ i.rev) else 0 := by
  simp only [opposite_row_sum (f := f) μ]
  rw [Finset.sum_sub_distrib, difference_sum]

end BMSZ.Theory.Paper.JAMS.Family
