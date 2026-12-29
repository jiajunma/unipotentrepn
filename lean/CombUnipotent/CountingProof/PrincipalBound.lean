import CombUnipotent.CountingProof.DualClassical
import CombUnipotent.CountingProof.DualRows
import CombUnipotent.Orbit.ComplexPartition

/-! # Power ranks of the principal diagram

Each positive rank decreases by at least one at the next power.
For an even dimensional orthogonal space, evenness of the rank
in degree one sharpens this estimate by one.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

theorem rank_decrease (xs : DualPart) (r : ℕ) :
    (xs.map (· - (r+1))).sum ≤ (xs.map (· - r)).sum - 1 := by
  induction xs with
  | nil => simp
  | cons d xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem rank_step_bound (X : lie D) (hn : IsNilpotent X.val) (r : ℕ) :
    powerRank X.val (r+1) ≤ powerRank X.val r - 1 := by
  obtain ⟨xs, h⟩ := rows_exist hn
  rw [h.ranks, h.ranks]
  exact rank_decrease xs r

/-- The largest rank in degree one. In even orthogonal dimension
the first rank has to be even. -/
def firstBound (n : ℕ) (f : Family) : ℕ :=
  if formKind f = .orthogonal ∧ dimension n f % 2 = 0
  then dimension n f - 2 else dimension n f - 1

theorem first_bound (X : lie D) (hn : IsNilpotent X.val) :
    powerRank X.val 1 ≤ firstBound n f := by
  have hb := rank_step_bound X hn 0
  rw [Nat.zero_add, rank_zero, D.size] at hb
  unfold firstBound
  split
  · next h =>
    obtain ⟨C, hC⟩ := classical_realization D (by rw [h.1]; decide)
    have hs := (classical_lie_iff hC X.val).mp X.property
    have he := skew_rank_even hs 1 (by rw [hC.orthogonal_iff.mpr h.1]; norm_num)
    omega
  · exact hb

theorem principal_power (n : ℕ) (f : Family) (r : ℕ) :
    ((principalRows n f).map (· - (r+1))).sum = firstBound n f - r := by
  cases f with
  | classical s =>
    cases s <;> by_cases h : n = 0 <;>
      simp [principalRows, firstBound, formKind, dimension, h] <;> omega
  | _ =>
    by_cases h : n = 0 <;>
      simp [principalRows, firstBound, formKind, dimension, h] <;> omega

theorem principal_bound (X : lie D) (hn : IsNilpotent X.val) (r : ℕ) :
    powerRank X.val r ≤ ((principalRows n f).map (· - r)).sum := by
  cases r with
  | zero => simp [D.size, principal_size]
  | succ r =>
    rw [principal_power]
    induction r with
    | zero => exact first_bound X hn
    | succ r ih =>
      have := rank_step_bound X hn (r+1)
      omega

end BMSZ.Counting.DualGroup
