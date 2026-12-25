import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The joint Cartan kernel for theta lifting

We index both Cartan tuples from zero and extend chamber majorants to the entire
coordinate space using absolute values. The split at the diagonal of the rectangle
of mixed weights works even when a rank is zero. No sorting hypothesis is needed.
-/

noncomputable section
namespace BMSZ.Analysis
open Finset Real

abbrev Coord (n : ℕ) := Fin n → ℝ

variable {n m : ℕ}

/-- Sum of the nonnegative Cartan coordinates, without multiplicities. -/
def mass (t : Coord n) := ∑ i, |t i|

/-- The part of the half-sum of positive restricted roots depending on the index. -/
def moment (t : Coord n) := ∑ i, (i.val : ℝ) * |t i|

/-- Cross term in the logarithm of the oscillator majorant. -/
def mixed (t : Coord n) (r : Coord m) := ∑ i, ∑ j, min |t i| |r j|

/-- Linear form in the chamber, extended by taking coordinatewise absolute values. -/
def rho (a b ν : ℝ) (t : Coord n) := a * ν * mass t - b * moment t

/-- Exponent of the bound after the compact factors are absorbed in the seminorms.
Here N and N' are the dimensions of the two defining spaces. -/
def joint (a b N N' : ℝ) (t : Coord n) (r : Coord m) :=
  -a * N' * mass t - a * N * mass r + b * mixed t r

/-- Exponential part in Definition 6.5 for a μ-bounded coefficient. -/
def growth (a b ν μ : ℝ) (t : Coord n) := -a * μ * mass t - rho a b ν t

/-- Loss in the sufficient growth bound. The threshold δ is 2 or 4. -/
def loss (δ D : ℝ) := max (δ - D) 0

theorem loss_zero {δ D : ℝ} (h : δ ≤ D) : loss δ D = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem mass_nonneg (t : Coord n) : 0 ≤ mass t :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem coord_le_mass (t : Coord n) (i : Fin n) : |t i| ≤ mass t :=
  single_le_sum (f := fun j ↦ |t j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)

theorem moment_nonneg (t : Coord n) : 0 ≤ moment t :=
  sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

theorem paired_weights (t r : ℝ) :
    |t + r| + |t - r| = 2 * (|t| + |r| - min |t| |r|) := by
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

private theorem sum_lt (m i : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∑ j : Fin m, if j.val < i then u else 0) ≤ (i : ℝ) * u := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hu
  have h : (univ.filter (fun j : Fin m ↦ j.val < i)).card ≤ i := by
    refine le_trans ?_ (le_of_eq (card_range i))
    apply card_le_card_of_injOn Fin.val
    · intro x hx
      exact mem_range.mpr (mem_filter.mp hx).2
    · exact Fin.val_injective.injOn
  exact_mod_cast h

private theorem sum_eq (m i : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∑ j : Fin m, if j.val = i then u else 0) ≤ u := by
  by_cases hi : i < m
  · rw [sum_eq_single_of_mem (⟨i, hi⟩ : Fin m) (mem_univ _) (by
      intro j _ hj
      exact ite_eq_right (fun h ↦ hj (Fin.ext h)))]
    simp
  · rw [sum_eq_zero (fun j _ ↦ ite_eq_right (show j.val ≠ i from by omega))]
    exact hu

/-- Only the diagonal can cause a loss in the integrated growth exponent.
The other two triangles are absorbed by the two half-sums of positive roots. -/
theorem mixed_bound (t : Coord n) (r : Coord m) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    b * mixed t r ≤ b * moment t + b * moment r + max (b - d) 0 * mass t +
      d * ∑ j, min |r j| (mass t) := by
  let T := mass t
  let L := max (b - d) 0
  have hL : 0 ≤ L := le_max_right _ _
  have aux (i : Fin n) (j : Fin m) :
      b * min |t i| |r j| ≤
        (if j.val < i.val then b * |t i| else 0) +
        (if i.val < j.val then b * |r j| else 0) +
        (if j.val = i.val then L * |t i| else 0) +
        (if i.val = j.val then d * min |r j| T else 0) := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · simp only [h, not_lt.mpr h.le, h.ne, h.ne', ite_true, ite_false, zero_add, add_zero]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hb
    · simp only [h, lt_self_iff_false, ite_false, ite_true, add_zero, zero_add]
      have h₁ : b ≤ L + d := by
        have : b - d ≤ L := le_max_left _ _
        linarith
      have h₂ : min |t i| |r j| ≤ min |r j| T :=
        le_min (min_le_right _ _) ((min_le_left _ _).trans (coord_le_mass _ _))
      calc
        _ ≤ (L + d) * min |t i| |r j| :=
          mul_le_mul_of_nonneg_right h₁ (le_min (abs_nonneg _) (abs_nonneg _))
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hL)
            (mul_le_mul_of_nonneg_left h₂ hd)
    · simp only [h, not_lt.mpr h.le, h.ne, h.ne', ite_true, ite_false, add_zero]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hb
  unfold mixed
  simp only [Finset.mul_sum]
  refine (sum_le_sum (fun i _ ↦ sum_le_sum (fun j _ ↦ aux i j))).trans ?_
  simp only [sum_add_distrib, moment, mass, mul_sum]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine sum_le_sum fun i _ ↦ (sum_lt _ _ (mul_nonneg hb (abs_nonneg _))).trans ?_
    exact le_of_eq (by ring)
  · rw [sum_comm]
    refine sum_le_sum fun j _ ↦ (sum_lt _ _ (mul_nonneg hb (abs_nonneg _))).trans ?_
    exact le_of_eq (by ring)
  · exact sum_le_sum fun i _ ↦ sum_eq _ _ (mul_nonneg hL (abs_nonneg _))
  · rw [sum_comm]
    exact sum_le_sum fun j _ ↦ sum_eq _ _ (mul_nonneg hd
      (le_min (abs_nonneg _) (mass_nonneg t)))

/-- What remains after the compact interval controlled by the target is removed. -/
def excess (T : ℝ) (r : Coord m) := ∑ j, max (|r j| - T) 0

theorem excess_eq (T : ℝ) (r : Coord m) :
    excess T r = mass r - ∑ j, min |r j| T := by
  rw [mass, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [max_def, min_def]
  split_ifs <;> linarith

/-- Pointwise estimate including Haar density, both ranks and the exact remaining tail. -/
theorem first_exponent (t : Coord n) (r : Coord m)
    {a b δ N N' ν ν' μ D : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hδ : b = a * δ)
    (hD : D = μ + N - ν') (hd : 0 < D) :
    joint a b N N' t r + growth a b ν' μ r + 2 * rho a b ν' r ≤
      growth a b ν (N' - ν - loss δ D) t - a * D * excess (mass t) r := by
  have h := mixed_bound t r hb (mul_pos ha hd).le
  rw [show max (b - a * D) 0 = a * loss δ D by
    rw [loss, mul_max_of_nonneg _ _ ha.le, mul_zero, mul_sub, ← hδ]] at h
  rw [excess_eq]
  unfold joint growth rho
  rw [hD] at h ⊢
  linarith only [h]

/-- The margin for the second integral. -/
theorem second_exponent (t : Coord n) {a b ν η N'' : ℝ} (hb : 0 ≤ b) :
    growth a b ν η t - a * N'' * mass t + 2 * rho a b ν t ≤
      -(a * (η + N'' - ν)) * mass t := by
  unfold growth rho
  linarith only [mul_nonneg hb (moment_nonneg t)]

end BMSZ.Analysis
