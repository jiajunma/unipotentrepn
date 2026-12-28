import CombUnipotent.Theory.GoodIntegralActualPairList

/-! # The local compact input is equivalent to the tests that actually occur -/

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

theorem test_list_iff :
    LocalAssumptions (testList b) ↔
      Tests b ∧ ∀ (u : Tests b) (i : Index (forms b).stages)
        (e : (standard b u i).problem.s = .Cstar), LowerFamily.Tests (standard b u i).problem e := by
  constructor
  · intro H
    exact ⟨upper_models b,lower_models b⟩
  rintro ⟨w,f⟩
  refine {vacant with oscillatorModel := ?_}
  intro P h
  change P ∈ Problems b ∨ (∃ u : Tests b, P ∈ lowerTests b (standard b u)) at h
  rcases h with h|⟨u,i,e,a,r,rfl⟩
  · exact (tests_iff b).mp w _ h
  exact f u i e a r

theorem no_tests (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (F : Choices (forms b).stages) (f : FrameChoices b t h F) (c : CharacterCycles b t h F) :
    (core b).oscillatorTests = ∅ ∧ (combined b t h F f c).oscillatorTests = ∅ := ⟨rfl,rfl⟩

end BMSZ.Theory.GoodIntegral.Actual
