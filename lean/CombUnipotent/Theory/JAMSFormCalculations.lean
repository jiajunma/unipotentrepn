import CombUnipotent.Theory.JAMSFormShift

/-! # Diagonal weights, triangular entries and reflected sums -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem classical_rho_correction {f : Family} {n : ℕ} (hc : classicalSize f n) (i : Fin n) :
    (Family.linear.twiceRho n i.val : ℂ) - formSymmetry f = (f.twiceRho n i.val : ℂ) := by
  rcases hc with h | ⟨h, _⟩ <;> subst f <;>
    simp [twiceRho, formSymmetry] <;> push_cast <;> ring

theorem form_difference_fixed {f : Family} {n : ℕ} (hc : classicalSize f n) (z : ℂ) :
    formQuadratic hc - algebraMap ℂ (f.U n) z ∈ f.invariants n := by
  exact (f.invariants n).sub_mem (form_quadratic_fixed hc) ((f.invariants n).algebraMap_mem z)

theorem left_scaled_relation {R : Type} [Ring R] [Algebra ℂ R] (I : Submodule R R) (x : R) (c s :
    ℂ) (hx : x - algebraMap ℂ R s ∈ I) :
    c • x - algebraMap ℂ R (c * s) ∈ I := by
  rw [Algebra.smul_def, map_mul, ← mul_sub]
  simpa only [smul_eq_mul] using I.smul_mem (algebraMap ℂ R c) hx

theorem linear_rho_reflection {n : ℕ} (i : Fin n) :
    (Family.linear.twiceRho n i.rev.val : ℂ) = -(Family.linear.twiceRho n i.val : ℂ) := by
  have h : Family.linear.twiceRho n i.rev.val = -Family.linear.twiceRho n i.val := by
    have hi := i.isLt
    simp only [twiceRho, Fin.val_rev]
    omega
  rw [h, Int.cast_neg]

theorem opposite_row_sum {f : Family} {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) :
    (∑ j, if i < j then oppositeFactor f i j * (μ i - μ j) else 0) = (∑ j, if i < j then μ i - μ
      j else 0) - (if i < i.rev then formSymmetry f * (μ i - μ i.rev) else 0) := by
  let t := if i < i.rev then formSymmetry f * (μ i - μ i.rev) else 0
  have h : t = ∑ j : Fin n, if j = i.rev then t else 0 := by
    simp
  calc
    (∑ j, if i < j then oppositeFactor f i j * (μ i - μ j) else 0) =
        ∑ j : Fin n, ((if i < j then μ i - μ j else 0) - (if j = i.rev then t else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : j = i.rev
      · subst j
        by_cases hi : i < i.rev <;> simp [t, oppositeFactor, hi] <;> ring
      · simp [he, oppositeFactor]
    _ = (∑ j, if i < j then μ i - μ j else 0) -
        (if i < i.rev then formSymmetry f * (μ i - μ i.rev) else 0) := by
      rw [Finset.sum_sub_distrib, ← h]

theorem projected_diagonal_weight {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) (i : Fin n) :
    weight l (projectedUnit hc i i) = projectedShift f n l i := by
  have hs (j : Fin n) :
      (∑ k : Fin n, formLeading f n l k * (Matrix.single j j (1 : ℂ) k k)) =
        formLeading f n l j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Matrix.single, hk, Ne.symm hk]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hweight :
      weight l (projectedUnit hc i i) =
        ∑ k : Fin n,
          (formLeading f n l k * Matrix.single i i (1 : ℂ) k k -
            formLeading f n l k * Matrix.single i.rev i.rev (1 : ℂ) k k) := by
    unfold weight
    rw [hl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [projected_diagonal_matrix, Matrix.sub_apply]
    by_cases h : k.val < n / 2 <;> simp [formLeading, leadingPart, h, mul_sub]
  unfold projectedShift
  rw [hweight, Finset.sum_sub_distrib, hs i, hs i.rev] <;> rfl

theorem projected_raising_weight {f : Family} {n : ℕ} (hc : classicalSize f n) (l : List ℤ) {i j :
    Fin n} (hij : i < j) :
    weight l (projectedUnit hc i j) = 0 := by
  classical
  unfold weight
  apply Finset.sum_eq_zero
  intro k _
  have he (a b : Fin n) (h : a < b) : Matrix.single a b (1 : ℂ) k k = 0 := by
    by_cases hk : k = a
    · subst k
      simp [Matrix.single, h.ne, h.ne']
    · simp [Matrix.single, hk, Ne.symm hk]
  rw [projected_unit_pair hc i j, Matrix.sub_apply, Matrix.smul_apply,
    he i j hij, he j.rev i.rev (Fin.rev_lt_rev.mpr hij)]
  simp

theorem projected_shift_first {f : Family} {n : ℕ} (l : List ℤ) {i : Fin n} (hi : i.val < n / 2) :
    projectedShift f n l i = ((l.getD i.val 0 - f.twiceRho n i.val : ℤ) : ℂ) / 2 := by
  have hrev : ¬ i.rev.val < n / 2 := by
    rw [Fin.val_rev]
    omega
  simp only [projectedShift, formLeading, leadingPart, if_pos hi, if_neg hrev, sub_zero]

theorem projected_shift_rev {f : Family} {n : ℕ} (l : List ℤ) (i : Fin n) :
    projectedShift f n l i.rev = -projectedShift f n l i := by
  unfold projectedShift
  simp only [Fin.rev_rev, neg_sub]

theorem projected_upper {f : Family} {n : ℕ} (hc : classicalSize f n) {i j : Fin n} (hij : i ≤ j)
    (a b : Fin n) (hab : b < a) :
    (projectedUnit hc i j).val a b = 0 := by
  have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
  rw [projected_unit_pair, Matrix.sub_apply, Matrix.smul_apply, unit_triangular i j hij a b hab, unit_triangular j.rev i.rev hrev a b hab, smul_zero, sub_zero]

theorem shifted_double_square (l r : ℤ) :
    2 * ((((l - r : ℤ) : ℂ) / 2) ^ 2 + (r : ℂ) * (((l - r : ℤ) : ℂ) / 2)) = (((l ^ 2 : ℤ) : ℂ) -
      ((r ^ 2 : ℤ) : ℂ)) / 2 := by
  rw [shifted_square l r]
  ring

theorem first_half_sum {n : ℕ} (u : ℕ → ℂ) :
    (∑ i : Fin n, if i.val < n / 2 then u i.val else 0) = ∑ i : Fin (n / 2), u i.val := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun i h ↦ (⟨i.val, (Finset.mem_filter.mp h).2⟩ : Fin (n / 2))) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj he
    exact Fin.ext (congrArg (fun x : Fin (n / 2) ↦ x.val) he)
  · intro k hk
    let i : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.div_le_self n 2)⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
  · intro i hi
    rfl

theorem form_scalar_real (f : Family) (n : ℕ) (l : List ℤ) :
    (formScalar f n l).re = (((∑ i : Fin (n / 2), (l.getD i.val 0) ^ 2 : ℤ) : ℝ) - ((∑ i : Fin
      (n / 2), (f.twiceRho n i.val) ^ 2 : ℤ) : ℝ)) / 2 := by
  rw [formScalar, Complex.div_ofNat_re, Complex.sub_re, Complex.intCast_re, Complex.intCast_re]

theorem sum_reflected_halves {n : ℕ} (u : Fin n → ℂ) (hr : ∀ i, u i.rev = u i) (hz : ∀ i, i = i.rev
    → u i = 0) :
    (∑ i, u i) = 2 * ∑ i, if i.val < n / 2 then u i else 0 := by
  let w : Fin n → ℂ := fun i ↦ if i.val < n / 2 then u i else 0
  have hw : (∑ i : Fin n, w i.rev) = ∑ i : Fin n, w i :=
    Equiv.sum_comp Fin.revPerm w
  change (∑ i : Fin n, u i) = 2 * ∑ i : Fin n, w i
  calc
    (∑ i : Fin n, u i) = ∑ i : Fin n, (w i + w i.rev) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, first_half_iff, Fin.rev_rev, hr]
      rcases lt_trichotomy i i.rev with h | h | h
      · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
      · rw [if_neg (not_lt.mpr (le_of_eq h.symm)),
            if_neg (not_lt.mpr (le_of_eq h)), add_zero, hz i h]
      · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add]
    _ = 2 * ∑ i : Fin n, w i := by
      rw [Finset.sum_add_distrib, hw, two_mul]

end BMSZ.Theory.Paper.JAMS.Family
