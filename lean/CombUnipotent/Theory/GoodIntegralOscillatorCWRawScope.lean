import CombUnipotent.Theory.GoodIntegralOscillatorCWRaw
import CombUnipotent.Theory.GoodIntegralOscillatorCWEndpoint

/-! # Comparison and upper closure on the original list of doubled groups -/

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

variable {E : LocalData} [LocalAssumptions E]
  (p : ∀ i, pairs (doubledGroup b i) ⊆ E.howePairs)
  (r : ∀ i, characters (doubledGroup b i) ∈ E.characters (doubledGroup b i).G)
  (u : Tests b) (i : Index (forms b).stages)

include p r

theorem raw_comparison (h : SiegelLength.Bounds (Actual.standard b u i).problem) :
    (Actual.standard b u i).problem.Rallis :=
  of_pairs (Actual.standard b u i).problem (p i) (r i) h

theorem raw_closed_upper (hc : (Actual.standard b u i).problem.s = .Cstar) :
    SiegelFrobenius.ClosedSum (Actual.standard b u i).problem.factors :=
  upper_star (Actual.standard b u i).problem (p i) (r i) hc

end OscillatorChoice.Rallis.CW.Images

end BMSZ.Theory.GoodIntegral
