import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Symmetric.MarkedRootSumTerms
import Mathlib.Order.Interval.Finset.Fin

/-! # Positive root sums and the signed row multiplicity in the standard chamber -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem upper_count {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    (∑ j, if i < j then x i else 0) = ((n - 1 - i.val : ℕ) : ℂ) * x i := by
  have hfilter : Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by
    ext j
    simp
  have hcard : (Finset.Ioi i).card = n - 1 - i.val := by
    rw [Fin.card_Ioi] <;> omega
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, hcard]

theorem lower_count {n : ℕ} (x : Fin n → ℂ) (j : Fin n) :
    (∑ i, if i < j then x j else 0) = (j.val : ℂ) * x j := by
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter (fun i : Fin n => i < j)) = Finset.Iio j := by
    ext i
    simp
  rw [h, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]

theorem signed_count {n : ℕ} (i : Fin n) :
    ((n - 1 - i.val : ℕ) : ℂ) - (i.val : ℂ) = (Family.linear.twiceRho n i.val : ℂ) := by
  have h : ((n - 1 - i.val : ℕ) : ℤ) - (i.val : ℤ) =
      Family.linear.twiceRho n i.val := by
    change ((n - 1 - i.val : ℕ) : ℤ) - (i.val : ℤ) =
      (n : ℤ) - 1 - 2 * (i.val : ℤ)
    have hi : i.val < n := i.isLt
    omega
  exact_mod_cast h

theorem root_sum_on_diagonal {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ
    V) (w : Fin n → ℂ) (d : diagonalLie B) :
    (∑ i, w i * entry B d.val i i) = BMSZ.Counting.Symmetric.Marked.Cartan.weight B w d := by
  exact (weight_apply B w d).symm

theorem positive_sum_coordinates {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin
    n) ℂ V) (d : diagonalLie B) :
    (∑ α ∈ positives B (Equiv.refl _), α d) = ∑ i, ∑ j, if i < j then coordinate B i d -
      coordinate B j d else 0 := by
  refine (sum_positives B (Equiv.refl _) (fun α ↦ α d)).trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i < j <;>
    simp only [Equiv.refl_apply, h, if_true, if_false, root_apply]

theorem root_sum_split {n : ℕ} (x : Fin n → ℂ) :
    (∑ i, ∑ j, if i < j then x i - x j else 0) = (∑ i, ∑ j, if i < j then x i else 0) - ∑ j, ∑
      i, if i < j then x j else 0 := by
  have hsum : (∑ j, ∑ i, if i < j then x j else 0) =
      ∑ i, ∑ j, if i < j then x j else 0 := Finset.sum_comm
  rw [hsum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h]

end BMSZ.Theory.Paper.JAMS.Family
