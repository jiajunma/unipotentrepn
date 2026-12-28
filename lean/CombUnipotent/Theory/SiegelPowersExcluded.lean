import CombUnipotent.Theory.SiegelCircleGrades
import CombUnipotent.Theory.SiegelRankOneVacuum

/-! # Compact vacuum weights outside the oscillator range -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

variable {S A U R : ClassicalGroup} {l m n : ℕ}

/-- The indicated side of the source has fewer rows than the positive
target dimension, while the test character differs from the vacuum by
a strictly positive power of the oriented determinant. -/
def Excluded (d : ClassicalGroup.Diagram S A U R l m n)
    (η : R.native.K → ℂ) : Prop :=
  ∃ (b : Bool) (k : ℕ), R.space.d = -1 ∧
    (if b then S.space.gradingSignature.1 else S.space.gradingSignature.2) <
      R.space.gradingSignature.1 ∧ 0 < k ∧
    ∀ a : R.native.K, SiegelSeed.vacuum d a.val =
      (SiegelCircle.angle b (SiegelRankOne.det R a)) ^ k * η a

/-- The analytic vanishing principle, separated from the signature calculation. -/
def Exclusion : Prop :=
  ∀ {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
    (η : R.native.K → ℂ), Excluded d η → ∀ y : Model n,
      (∀ a : R.native.K, (Symplectic.target d.ambient).act a.val y = η a • y) → y = 0

end BMSZ.Theory.SiegelPowers
