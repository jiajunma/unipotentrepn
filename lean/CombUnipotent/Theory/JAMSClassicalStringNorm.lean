import CombUnipotent.Theory.JAMSClassicalSquarePairs
import Mathlib.Tactic.Positivity

/-! # Paired spectra and the sharp two-row inequality -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Roots (principalRows)
open BMSZ.Theory.Paper.JAMS.NeutralSquare

theorem paired_neutral_square (xs : DualPart) {r : ℕ} (hl : (Neutral.values xs).length = r) :
    2 * (∑ i : Fin r, ((Neutral.values xs).getD i.val 0) ^ 2) = NeutralSquare.norm xs := by
  rw [getD_squares _ hl, ← opposite_pair_squares _ (xs.sum % 2)]
  have h := (linear_string_spectrum xs).trans (paired_string_spectrum xs)
  rw [← (h.map (fun z : ℤ ↦ z ^ 2)).sum_eq]
  exact sorted_squares (UnitaryLift.parameter xs)

theorem orthogonal_two_row_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rhoNorm a + rhoNorm b ≤ rhoNorm (a + b - 1) ∧ (rhoNorm (a + b - 1) ≤ rhoNorm a + rhoNorm b →
      a = 1 ∨ b = 1) := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hsize : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
      rw [hsize, orthogonal_merge_formula a b]
      have hP : 0 ≤ (a : ℤ) * b * ((a : ℤ) + b + 2) := by positivity
      constructor
      · omega
      · intro h
        by_cases ha0 : a = 0
        · omega
        · by_cases hb0 : b = 0
          · omega
          · have haZ : (0 : ℤ) < (a : ℤ) := by omega
            have hbZ : (0 : ℤ) < (b : ℤ) := by omega
            have htail : 0 < (a : ℤ) + b + 2 := by positivity
            have hP' : 0 < (a : ℤ) * b * ((a : ℤ) + b + 2) :=
              mul_pos (mul_pos haZ hbZ) htail
            omega

theorem string_norm_single (a : ℕ) :
    NeutralSquare.norm [a] = rhoNorm a := by rw [norm_cons, norm_nil, add_zero]

theorem zero_string_norm :
    rhoNorm 0 = 0 ∧ rhoNorm 1 = 0 := by
  constructor
  · have h := rho_cube 0
    norm_num at h
    omega
  · have h := rho_cube 1
    norm_num at h
    omega

theorem string_zero_size {xs : DualPart} (hp : ∀ i ∈ xs, 0 < i) (hz : xs.sum = 0) :
    xs = [] := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    have ha : 0 < a := hp a (by simp)
    simp only [List.sum_cons] at hz
    omega

theorem positive_string_increment {m : ℕ} (hm : 0 < m) :
    rhoNorm m < rhoNorm (m + 1) := by
  rw [string_square_successor]
  apply lt_add_of_pos_right
  positivity

end BMSZ.Theory.Paper.JAMS.Family
