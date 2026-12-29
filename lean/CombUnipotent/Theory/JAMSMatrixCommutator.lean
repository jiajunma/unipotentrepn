import Mathlib.Data.Matrix.Basis
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! # Matrix units and the two contractions in the quadratic commutator -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Quadratic
open Matrix

theorem matrix_unit_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ) = A := by
  classical
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Matrix.single, smul_eq_mul]
    · intro j _ hj
      simp [Matrix.single, smul_eq_mul, hj, Ne.symm hj]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [Matrix.single, smul_eq_mul, hi, Ne.symm hi]
  · simp

theorem unit_triangular {n : ℕ} (i j : Fin n) (h : i ≤ j) (a b : Fin n) (hab : b < a) :
    Matrix.single i j (1 : ℂ) a b = 0 := by
  classical
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      exact (not_lt_of_ge h hab).elim
    · have hb' : j ≠ b := fun e => hb e.symm
      simp [Matrix.single, hb, hb']
  · have ha' : i ≠ a := fun e => ha e.symm
    simp [Matrix.single, ha, ha']

theorem upper_triangle_sum {A : Type} [AddCommMonoid A] {n : ℕ} (f : Fin n → Fin n → A) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  classical
  have hpoint (i j : Fin n) :
      f i j =
        (if i = j then f i j else 0) +
          ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hji : ¬j < i := not_lt_of_ge hlt.le
      simp [hlt, hji, hlt.ne]
    · subst j
      simp
    · have hij : ¬i < j := not_lt_of_ge hgt.le
      simp [hgt, hij, hgt.ne']
  have hdiag :
      (∑ i, ∑ j, if i = j then f i j else 0) = ∑ i, f i i := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hswap :
      (∑ i, ∑ j, if j < i then f i j else 0) =
        ∑ i, ∑ j, if i < j then f j i else 0 := by
    rw [Finset.sum_comm]
  have hadd :
      (∑ i, ∑ j, if i < j then f i j else 0) +
          (∑ i, ∑ j, if i < j then f j i else 0) =
        ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j <;> simp [h]
  calc
    (∑ i, ∑ j, f i j) =
        ∑ i, ∑ j, ((if i = j then f i j else 0) +
          ((if i < j then f i j else 0) + (if j < i then f i j else 0))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hpoint i j
    _ = (∑ i, ∑ j, if i = j then f i j else 0) +
          ((∑ i, ∑ j, if i < j then f i j else 0) +
            (∑ i, ∑ j, if j < i then f i j else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ = (∑ i, f i i) +
          ((∑ i, ∑ j, if i < j then f i j else 0) +
            (∑ i, ∑ j, if i < j then f j i else 0)) := by
      rw [hdiag, hswap]
    _ = (∑ i, f i i) + ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
      rw [hadd]

theorem commute_linear_combination {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} (z : R)
    (E : Fin n → Fin n → R) (c : Fin n → Fin n → ℂ) (h : ∀ i j, E i j * z = z * E i j) :
    (∑ i, ∑ j, c i j • E i j) * z = z * ∑ i, ∑ j, c i j • E i j := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [smul_mul_assoc, mul_smul_comm, h i j]

end BMSZ.Theory.Paper.JAMS.Quadratic
