import CombUnipotent.Theory.GoodIntegralActualPairEquiv
import CombUnipotent.Theory.SiegelDeterminantSeparate
import CombUnipotent.Theory.GoodIntegralOscillatorLowerData

/-! # The principal series inputs after constructing the distributions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
open OscillatorChoice.Rallis ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors
open SiegelFrobenius
open SiegelRegistered (endpoint)

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (Q : SiegelProblem)

/-- The inputs on the principal series side of Lemma 7.9(d). The smaller
families, distributions, signs and simplicity are constructed. -/
structure LowerStructure (hc : Q.s = .Cstar) where
  test : Set (Q.R.G → ℂ)
  regular : 2 < Q.xs.sum → ∀ j, LowerFamily.Regular Q hc j test
  factorization : SiegelResidual.Factor Q.factors test
  closed : SiegelResidual.ClosedData Q.factors (LowerFamily.Z Q hc)
  upper : SiegelTypes.Mutual Q
  lower : SiegelTypes.Smaller Q (LowerFamily.Z Q hc)
  length : SiegelResidual.AtMost (SiegelResidual.factor Q.factors).τ (Q.xs.sum + 1)

theorem LowerStructure.models {Q : SiegelProblem} {hc : Q.s = .Cstar}
    (h : LowerStructure Q hc) (ht : LowerFamily.Tests Q hc) : SiegelCriterion.Models Q :=
  SiegelTypes.residual Q hc (LowerFamily.Z Q hc) h.upper h.lower
    (LowerFamily.matched Q hc) (LowerFamily.simple_of_tests Q hc ht)
    (fun j ↦ LowerFamily.duality Q hc j h.test ht h.regular)
    h.factorization h.closed h.length

theorem direct_types (hc : Q.s ≠ .Cstar)
    (t : Q.s = .B ∨ Q.s = .D → SiegelTypes.Mutual Q) : SiegelTypes.Mutual Q := by
  rcases SiegelBoundary.signatures Q with h|h|h|h|h|h
  · exact t (.inl h)
  · exact t (.inr h)
  · exact SiegelTypes.of_upper _ (SiegelDeterminant.upper Q (.inl h))
  · exact SiegelTypes.of_upper _ (SiegelDeterminant.upper Q (.inr h))
  · exact (hc h).elim
  have : Subsingleton (Cases Q.s Q.xs) := only_upper h
  exact fun i j _ _ ↦ Subsingleton.elim i j

/-- For the direct sum, generation and a length bound are alternatives.
The single quaternionic term also admits the irreducibility test. -/
def DirectStructure : Prop :=
  ClosedSum Q.factors ∧
    (((Q.s = .B ∨ Q.s = .D → SiegelTypes.Mutual Q) ∧
      (Generate Q.factors ∨ SiegelResidual.AtMost (act Q.factors)
        (SiegelCriterion.length Q.s Q.xs.sum))) ∨
    (Q.s = .Dstar ∧ Positive.Irreducible (fun g ↦ (act Q.factors g).toLinearMap)))

theorem DirectStructure.models {Q : SiegelProblem} (h : DirectStructure Q)
    (hc : Q.s ≠ .Cstar) : SiegelCriterion.Models Q := by
  rcases h with ⟨c,⟨s,g|l⟩|⟨d,i⟩⟩
  · exact SiegelTypes.by_generation Q hc c (direct_types Q hc s) g
  · exact SiegelTypes.by_length Q hc c (direct_types Q hc s) l
  exact .quaternionic d (SiegelBoundary.upper Q) c i

def CompactConditions : Prop :=
  if hc : Q.s = .Cstar then
    if Q.xs.sum = 2 then Nonempty (SiegelFourier.HC Q) else Nonempty (LowerStructure Q hc)
  else DirectStructure Q

end BMSZ.Theory.GoodIntegral.Actual
