import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The squared norm and ordered differences of a dominant weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest
open Finset

theorem imaginary_equal {n : ℕ} (μ : Fin n → ℂ) (hd : ∀ i j, i < j → ∃ m : ℕ, μ i - μ j = m)
    (i j : Fin n) :
    (μ i).im = (μ j).im := by
  have h : ∀ a b : Fin n, a < b → (μ a).im = (μ b).im := by
    intro a b hab
    obtain ⟨m, hm⟩ := hd a b hab
    have him := congrArg Complex.im hm
    rw [Complex.sub_im, Complex.natCast_im] at him
    exact sub_eq_zero.mp him
  rcases lt_trichotomy i j with hij | hij | hij
  · exact h i j hij
  · subst j
    rfl
  · exact (h j i hij).symm

theorem square_sum_nonneg {n : ℕ} (μ : Fin n → ℂ) (hr : ∀ i, (μ i).im = 0) :
    0 ≤ (∑ i, μ i ^ 2).re := by
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [pow_two, Complex.mul_re, hr i, zero_mul, sub_zero]
  exact mul_self_nonneg _

theorem difference_sum_nonneg {n : ℕ} (μ : Fin n → ℂ) (h : ∀ i j, i < j → 0 ≤ (μ i - μ j).re) :
    0 ≤ (∑ i, ∑ j, if i < j then μ i - μ j else 0).re := by
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  by_cases hij : i < j
  · rw [if_pos hij]
    exact h i j hij
  · rw [if_neg hij, Complex.zero_re]

theorem weight_diagonal_sum {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (μ : Fin n → ℂ)
    (x : Fin n → Fin n → V) (v : V) (h : ∀ i, x i i = μ i ^ 2 • v) :
    (∑ i, x i i) = (∑ i, μ i ^ 2) • v := by
  let f : ℂ →+ V :=
    { toFun := fun z ↦ z • v
      map_zero' := zero_smul ℂ v
      map_add' := fun a b ↦ add_smul a b v }
  calc
    (∑ i, x i i) = ∑ i, μ i ^ 2 • v :=
      Finset.sum_congr rfl (fun i _ ↦ h i)
    _ = (∑ i, μ i ^ 2) • v :=
      (map_sum f (fun i ↦ μ i ^ 2) Finset.univ).symm

theorem weight_pair_sum {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (μ : Fin n → ℂ)
    (x : Fin n → Fin n → V) (v : V) (h : ∀ i j, i < j → x i j + x j i = (μ i - μ j) • v) :
    (∑ i, ∑ j, if i < j then x i j + x j i else 0) = (∑ i, ∑ j, if i < j then μ i - μ j else 0) • v := by
  let f : ℂ →+ V :=
    { toFun := fun z ↦ z • v
      map_zero' := zero_smul ℂ v
      map_add' := fun a b ↦ add_smul a b v }
  change _ = f (∑ i : Fin n, ∑ j : Fin n, if i < j then μ i - μ j else 0)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · rw [if_pos hij, if_pos hij]
    exact h i j hij
  · rw [if_neg hij, if_neg hij, map_zero]

theorem two_scalars {V : Type} [AddCommGroup V] [Module ℂ V] (v : V) (hv : v ≠ 0) (a b : ℂ)
    (h : a • v = b • v) :
    a = b := by
  by_contra hne
  have hzero : (a - b) • v = 0 := by
    rw [sub_smul, h, sub_self]
  apply hv
  calc
    v = (1 : ℂ) • v := (one_smul ℂ v).symm
    _ = ((a - b)⁻¹ * (a - b)) • v := by
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
    _ = 0 := by rw [mul_smul, hzero, smul_zero]

end BMSZ.Theory.Paper.JAMS.Highest
