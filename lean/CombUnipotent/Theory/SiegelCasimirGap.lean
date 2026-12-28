import CombUnipotent.Theory.SiegelStepsRows

/-! # The Casimir increments on the two compact groups -/

noncomputable section

namespace BMSZ.Theory.SiegelCasimir
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelBarrier SiegelSteps
variable {n : ℕ} {b : Bool} {x y : Fin n → ℕ} {i : Fin n}

/-- The split orthogonal operator is the commutator alone.
The normalized quaternionic character contributes one additional term. -/
def offset (b : Bool) : ℤ := if b then 1 else 0

/-- Positive compact Casimir, in the Euclidean coordinates on weights
of type B or C. Indices start at zero. -/
def eigenvalue (b : Bool) (x : Fin n → ℕ) : ℤ :=
  ∑ i, (x i : ℤ) * (x i + 2*((n:ℤ) - i.val) - 1 + offset b)

theorem gap (b : Bool) (hi : 0 < x i) :
    eigenvalue b x - eigenvalue b (down x i) = 2 * returnRate x i + offset b := by
  unfold eigenvalue
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · have he : (down x i i:ℤ) = (x i:ℤ) - 1 := by
      simp [down,Nat.cast_sub hi]
    rw [he,returnRate]
    ring
  · intro j _ hj
    simp [down,Function.update_of_ne hj]
  simp

theorem up (b : Bool) (hi : 0 < x i) :
    eigenvalue b x - eigenvalue b (down x i) - offset b = 2 * returnRate x i := by
  rw [gap b hi,add_sub_cancel_right]

theorem back (b : Bool) (hi : 0 < x i) : eigenvalue b (down x i) - eigenvalue b x -
    offset b = (if b then -2 else 2) * lowerRate b x i := by
  have he := gap b hi
  cases b <;> simp only [offset,lowerRate,Bool.false_eq_true,↓reduceIte] at * <;> omega

end BMSZ.Theory.SiegelCasimir
