import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryBilinear
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryWitness

/-! # Using the joint Howe statements already registered for continuous pairings -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open



namespace Problem

variable (P : Problem)

/-- Choose the normalized oscillator on the two specified covers. -/
def normalizedModel : OscillatorChoice.Standard P.R P.S := by
  let h := P.r.oscillator P.s P.appears.matching
  exact ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1.some,
    P.r,P.s,h.choose_spec.choose_spec.2⟩

def howePair : GoodCoinvariant.Pair := OrdinaryPair.restricted P.normalizedModel

theorem of_bilinear (hc : P.howePair.Closed) (hh : P.howePair.Howe) : P.Ordinary :=
  ordinary_iff.mpr ⟨P.normalizedModel,OrdinaryPair.sufficient P.normalizedModel hc hh⟩

theorem of_registered {D : LocalData} [LocalAssumptions D] (h : P.howePair ∈ D.howePairs) :
    P.Ordinary :=
  P.of_bilinear (LocalAssumptions.howeClosure _ h) (LocalAssumptions.howeBilinear _ h)

end Problem
end OscillatorChoice.Rallis

open Analysis
open Analysis (Kind Model)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.Heisenberg Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Module
open Orbit.MYD _root_.ILS GoodOscillator
namespace Actual
open OscillatorChoice OscillatorChoice.SignatureData OscillatorChoice.Rallis
open ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors
variable {D : LocalData} {M : Models} (b : Catalog D M)
  [LocalAssumptions (core b)]

/-- An alternative ledger using only the pre-existing bilinear Howe
and category-closure fields. -/
def scalarPairs : LocalData where
  howePairs := OscillatorChoice.Rallis.Problem.howePair '' (testList b).oscillatorTests

theorem scalarPairs_ordinary [LocalAssumptions (scalarPairs b)] :
    ∀ P ∈ (testList b).oscillatorTests, P.Ordinary :=
  fun P hp ↦ P.of_registered (D := scalarPairs b) ⟨P,hp,rfl⟩

theorem testList_of_scalarPairs [LocalAssumptions (scalarPairs b)] :
    LocalAssumptions (testList b) :=
  testList_of_ordinary b (scalarPairs_ordinary b)

end Actual

end BMSZ.Theory.GoodIntegral
