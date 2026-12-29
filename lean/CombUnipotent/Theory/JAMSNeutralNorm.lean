import CombUnipotent.Theory.JAMSStringSquares
import CombUnipotent.Theory.JAMSStringSquaresProofs
import CombUnipotent.Theory.JAMSStringSquaresIdentities
import CombUnipotent.Theory.JAMSScalarKernelProofs

/-! # The squared length of a doubled neutral string -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.NeutralSquare

open Orbit

/-- Squared norm of twice rho in complex matrix size n. -/
def rhoNorm (n : ℕ) : ℤ :=
  ∑ i : Fin n, Family.linear.twiceRho n i.val ^ 2

/-- Before sorting, each row contributes a separate multiset of weights. -/
def norm (xs : DualPart) : ℤ :=
  ((UnitaryLift.parameter xs).map (fun z : ℤ ↦ z ^ 2)).sum

theorem rho_succ (n : ℕ) :
    rhoNorm (n + 1) = (n : ℤ) ^ 2 + (rhoNorm n + n) := by
  unfold rhoNorm
  rw [Fin.sum_univ_succ]
  have hz : Family.linear.twiceRho (n + 1) (0 : Fin (n + 1)).val = n := by
    simp [Family.twiceRho]
  rw [hz]
  simp only [rho_square_shift]
  rw [square_tail (fun i : Fin n ↦ Family.linear.twiceRho n i.val) (SplitCenter.linear_rho_sum n)]

theorem rho_cube (n : ℕ) : 3 * rhoNorm n = (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => simp [rhoNorm]
  | succ n ih =>
    rw [rho_succ, Nat.cast_succ]
    exact cube_induction _ _ ih

theorem norm_nil : norm [] = 0 := by
  simp [norm, UnitaryLift.parameter]

theorem norm_cons (a : ℕ) (xs : DualPart) :
    norm (a :: xs) = rhoNorm a + norm xs := by
  unfold norm
  rw [UnitaryLift.parameter, Multiset.map_add, Multiset.sum_add, row_as_rho,
    index_square_sum]
  rfl

theorem norm_cube (xs : DualPart) :
    3 * norm xs = (xs.map fun a : ℕ ↦ (a : ℤ) ^ 3 - a).sum := by
  induction xs with
  | nil => simp [norm_nil]
  | cons a xs ih => rw [norm_cons, mul_add, rho_cube, ih, List.map_cons, List.sum_cons]

/-- Combining two strings increases the square sum by exactly this product. -/
theorem rho_merge (a b : ℕ) :
    rhoNorm (a + b) = rhoNorm a + rhoNorm b + (a : ℤ) * b * ((a : ℤ) + b) := by
  have h := row_merge_difference (a : ℤ) b
  have hc := rho_cube (a + b)
  rw [Nat.cast_add] at hc
  rw [← hc, ← rho_cube a, ← rho_cube b, mul_assoc (3 : ℤ), mul_assoc (3 : ℤ)] at h
  omega

theorem norm_le (xs : DualPart) : norm xs ≤ rhoNorm xs.sum := by
  induction xs with
  | nil =>
    have hz := rho_cube 0
    simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), sub_zero] at hz
    rw [norm_nil, List.sum_nil]
    omega
  | cons a xs ih =>
    rw [norm_cons, List.sum_cons, rho_merge]
    have h : (0 : ℤ) ≤ (a : ℤ) * xs.sum * ((a : ℤ) + xs.sum) :=
      mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    omega

theorem norm_lt {xs : DualPart} (hp : ∀ i ∈ xs, 0 < i) (hl : 2 ≤ xs.length) :
    norm xs < rhoNorm xs.sum := by
  cases xs with
  | nil => simp at hl
  | cons a xs =>
    have hxs := positive_tail (xs := xs) (fun i hi ↦ hp i (List.mem_cons_of_mem _ hi))
      (by simp only [List.length_cons] at hl; omega)
    have hpos := row_merge_strict (hp a (by simp)) hxs
    have h : 0 < (a : ℤ) * xs.sum * ((a : ℤ) + xs.sum) := by
      rw [mul_assoc (3 : ℤ), mul_assoc (3 : ℤ)] at hpos
      omega
    rw [norm_cons, List.sum_cons, rho_merge]
    have := norm_le xs
    omega

end BMSZ.Theory.Paper.JAMS.NeutralSquare
