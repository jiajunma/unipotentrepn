import CombUnipotent.Theory.JAMSNeutralSquare
import CombUnipotent.Theory.JAMSPrincipalWeight

/-! # Squares of opposite entries and the increments of a string -/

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

theorem opposite_pair_squares (l : List ℤ) (m : ℕ) :
    (((l.flatMap (fun a ↦ [a, -a])) ++ List.replicate m 0).map (fun z : ℤ ↦ z ^ 2)).sum = 2 *
      (l.map (fun z : ℤ ↦ z ^ 2)).sum := by
  induction l with
  | nil =>
      simp [List.map_replicate, List.sum_replicate]
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [List.append_assoc]
      nth_rewrite 1 [List.map_append]
      nth_rewrite 1 [List.sum_append]
      rw [ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring

theorem orthogonal_merge_formula (a b : ℕ) :
    rhoNorm (a + b + 1) = rhoNorm (a + 1) + rhoNorm (b + 1) + (a : ℤ) * b * ((a : ℤ) + b + 2) := by
  have h₁ := rho_cube (a + b + 1)
  have h₂ := rho_cube (a + 1)
  have h₃ := rho_cube (b + 1)
  push_cast at h₁ h₂ h₃
  have hmul : 3 * rhoNorm (a + b + 1) =
      3 * rhoNorm (a + 1) + 3 * rhoNorm (b + 1) +
        3 * ((a : ℤ) * b * ((a : ℤ) + b + 2)) := by
    linear_combination (norm := ring) h₁ - h₂ - h₃
  omega

theorem positive_parts_singleton {xs : DualPart} (hl : xs.length ≤ 1) (hs : 0 < xs.sum) :
    xs = [xs.sum] := by
  cases xs with
  | nil => simp at hs
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs => simp at hl

theorem string_square_successor (m : ℕ) :
    rhoNorm (m + 1) = rhoNorm m + (m : ℤ) * (m + 1) := by
  rw [rho_succ m]
  ring

end BMSZ.Theory.Paper.JAMS.Family
