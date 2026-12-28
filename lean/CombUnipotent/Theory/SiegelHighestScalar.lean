import CombUnipotent.Theory.SiegelHighestRoots

/-! # The type B and C scalar including the quaternionic offset -/

noncomputable section

namespace BMSZ.Theory.SiegelHighest
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
open SiegelCasimir
variable {m n : ℕ} {b : Bool} {x : Fin n → ℕ} {i j : Fin m}

theorem rank_le (h : m = if b then 2*n else 2*n+1) : 2*n ≤ m := by
  split at h <;> omega

theorem factor (x : Fin n → ℕ) (h : m = if b then 2*n else 2*n+1) (i : Fin n) :
    sumFactor b x (Fin.castLE (show n ≤ m by have := rank_le h; omega) i) =
      (x i:ℂ) + 2*((n:ℂ) - i.val) - 1 + offset b := by
  have hl := low (rank_le h) i
  have hr : i.val + 1 ≤ m := by have := rank_le h; omega
  simp only [sumFactor,start (rank_le h),count,Fin.rev_rev,ite_eq_left hl,
    ite_eq_right (not_lt.mpr hl.le),Fin.val_rev,Fin.val_castLE,Nat.cast_sub hr,
    Nat.cast_add,Nat.cast_one]
  cases b <;> simp [h,SiegelGenerator.sign,offset] <;> ring

theorem opposite (b : Bool) (x : Fin n → ℕ) (i : Fin m) :
    sumFactor b x i.rev = -sumFactor b x i := by
  rw [sumFactor,sumFactor,flip,Fin.rev_rev]
  ring

theorem scalar (x : Fin n → ℕ) (h : m = if b then 2*n else 2*n+1) :
    (∑ i : Fin m, ∑ j, contribution b x i j) = 2*(eigenvalue b x:ℂ) := by
  rw [flatten,pair (rank_le h),eigenvalue,Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [opposite,factor x h]
  push_cast
  ring

end BMSZ.Theory.SiegelHighest
