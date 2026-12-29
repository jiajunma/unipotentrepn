import CombUnipotent.Theory.GoodIntegralActualPairList

/-! # Partitioning the actual tests into the two families -/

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
    (∀ P ∈ testList b, P.Model) ↔
      Tests b ∧ ∀ (u : Tests b) (i : Index (forms b).stages)
        (e : (standard b u i).problem.s = .Cstar), LowerFamily.Tests (standard b u i).problem e := by
  constructor
  · intro H
    exact ⟨(tests_iff b).mpr (fun P hp ↦ H P (.inl hp)),
      fun u i e a r ↦ H _ (.inr ⟨u,i,e,a,r,rfl⟩)⟩
  rintro ⟨w,f⟩
  intro P h
  change P ∈ Problems b ∨ (∃ u : Tests b, P ∈ lowerTests b (standard b u)) at h
  rcases h with h|⟨u,i,e,a,r,rfl⟩
  · exact (tests_iff b).mp w _ h
  exact f u i e a r

end BMSZ.Theory.GoodIntegral.Actual
