import CombUnipotent.Theory.SiegelPowersMissing
import CombUnipotent.Theory.SiegelPowersRowModels
import CombUnipotent.Theory.SiegelDeterminantSeparate

/-! # All compact character tests for the upper and lower terms of Lemma 7.9 -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open SiegelCircle
open Family Family.SiegelFactors SiegelFrobenius

variable (P : SiegelProblem)

/-- All six families. Mutual occurrence in the upper Schwartz representations
forces equality of signatures and twists. -/
theorem upper : SiegelTypes.Mutual P := by
  rcases SiegelBoundary.signatures P with h|h|h|h|h|h
  · exact Signatures.mutual_upper P (.inl h) exclusion
  · exact Signatures.mutual_upper P (.inr (.inl h)) exclusion
  · exact SiegelTypes.of_upper _ (SiegelDeterminant.upper P (.inl h))
  · exact SiegelTypes.of_upper _ (SiegelDeterminant.upper P (.inr h))
  · exact Signatures.mutual_upper P (.inr (.inr h)) exclusion
  have : Subsingleton (Cases P.s P.xs) := only_upper h
  exact fun i j _ _ ↦ Subsingleton.elim i j

theorem separate (h : ClosedSum P.factors) : Separate P.factors :=
  SiegelTypes.separate P (closed_of_sum _ h) (upper P)

variable (hc : P.s = .Cstar) (Z : P.family.Residue (Lower P.xs))
  (hm : SiegelResidual.SignsMatch Z)

include hc hm

theorem smaller : SiegelTypes.Smaller P Z :=
  Signatures.smaller P hc Z hm exclusion

theorem disjoint (hi : SiegelResidual.Simple Z)
    (hC : SiegelResidual.ClosedData P.factors Z) :
    SiegelResidual.OppositeTypes P.factors Z :=
  Signatures.opposite P hc Z hm exclusion hi hC

end BMSZ.Theory.SiegelPowers
