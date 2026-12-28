import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryWitness
import CombUnipotent.Theory.GoodIntegralOscillatorCWRegistered
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryList

/-! # The same ambient Howe pairs recover all upper and lower oscillator tests -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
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
open Actual
open OscillatorChoice OscillatorChoice.SignatureData OscillatorChoice.Rallis
open ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors
namespace OscillatorChoice.Rallis.CW.Images
variable {D : LocalData} {M : Models} (b : Catalog D M)
  [LocalAssumptions (core b)]

def doubledGroup (i : Index (forms b).stages) : ClassicalGroup :=
  large ((forms b).stages.obj i.p)

variable {E : LocalData} [LocalAssumptions E]
  (p : ∀ i, pairs (doubledGroup b i) ⊆ E.howePairs)

include p

theorem upper_ordinary (i : Index (forms b).stages)
    (k : Source (program (forms b).stages i.p i.hd)) :
    ((Actual.initial b i).problem k).Ordinary := by
  let z := (Actual.initial b i).read k
  let e := phases z.standard
  exact Problem.ordinary_iff.mpr ⟨ambient z.d e,actual_howe z.d e (p i)⟩

theorem raw_upper : Tests b := fun i ↦ upper_of_ordinary b i (upper_ordinary b p i)

theorem raw_tests : LocalAssumptions (testList b) := by
  apply (test_list_iff b).mpr
  exact ⟨raw_upper b p,fun u i ↦ lower_tests (Actual.standard b u i).problem (p i)⟩

end OscillatorChoice.Rallis.CW.Images

end BMSZ.Theory.GoodIntegral
