import CombUnipotent.Howe.ScalarFamilyTests
import CombUnipotent.Theory.GoodIntegralActualTested
import CombUnipotent.Theory.GoodIntegralOscillatorSmaller

/-! # The exact upper and lower covers required in Lemma 7.9(e) -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

open OscillatorChoice.Rallis
open ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors

variable [LocalAssumptions (core b)]

/-- At size two the lower member is the trivial endpoint.
Index by a witness for the upper models so that the set is defined
before any local theorem on the set is invoked. -/
def lowerTests (F : Choices (forms b).stages) : Set OscillatorChoice.Rallis.Problem :=
  {P | ∃ (i : Index (forms b).stages) (e : (F i).problem.s = .Cstar)
      (a : 2 < (F i).problem.xs.sum) (r : Lower (F i).problem.xs),
      LowerFamily.problem (F i).problem e a r = P}

def testList : Set OscillatorChoice.Rallis.Problem :=
  Problems b ∪ {P | ∃ u : Tests b, P ∈ lowerTests b (standard b u)}

theorem required (u : Tests b) :
    testList b = Problems b ∪ lowerTests b (standard b u) := by
  apply Set.ext
  intro P
  change P ∈ Problems b ∨ (∃ w : Tests b, P ∈ lowerTests b (standard b w)) ↔ _
  exact or_congr Iff.rfl ⟨fun ⟨_,h⟩ ↦ h, fun h ↦ ⟨u,h⟩⟩

/-- The ordinary theorem constructs all upper flags directly from the raw data. -/
theorem upper_models : Tests b :=
  fun i ↦ Paper.Howe.actual_upper i (initial b i)

/-- Each use of a lower member belongs to the same normalized family. -/
theorem lower_models (u : Tests b) (i : Index (forms b).stages)
    (e : (standard b u i).problem.s = .Cstar) :
    LowerFamily.Tests (standard b u i).problem e :=
  fun a r ↦ Paper.Howe.actual_tests (initial b) (standard b u) _ (.inr ⟨i,e,a,r,rfl⟩)

end BMSZ.Theory.GoodIntegral.Actual
