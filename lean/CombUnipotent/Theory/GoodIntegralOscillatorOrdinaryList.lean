import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryUpper

/-! # Restoring the former oscillator test list from ordinary pairwise finiteness -/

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
namespace Actual
open OscillatorChoice OscillatorChoice.SignatureData OscillatorChoice.Rallis
open ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors
variable {D : LocalData} {M : Models} (b : Catalog D M)
  [LocalAssumptions (core b)]

theorem lower_of_ordinary (P : SiegelProblem) (hc : P.s = .Cstar)
    (h : ∀ hk j, (LowerFamily.problem P hc hk j).Ordinary) :
    LowerFamily.Tests P hc := by
  apply LowerFamily.tests_of_ordinary
  intro hk j
  exact h hk j _ _ (((LowerFamily.Z P hc).d j).D₀)
    (((LowerFamily.Z P hc).phase j).ambient.normalized _ _
      (LowerFamily.problem P hc hk j).appears.matching)

/-- The smaller list contains only full theta finiteness and Howe
uniqueness on the original normalized pairs. -/
theorem testList_of_ordinary (h : ∀ P ∈ (testList b).oscillatorTests, P.Ordinary) :
    LocalAssumptions (testList b) := by
  apply (test_list_iff b).mpr
  refine ⟨tests_of_ordinary b (fun P hp ↦ h P (.inl hp)),?_⟩
  intro u i hc
  exact lower_of_ordinary (standard b u i).problem hc fun hk j ↦
    h _ (.inr ⟨u,i,hc,hk,j,rfl⟩)

theorem restore_models (h : ∀ P ∈ (testList b).oscillatorTests, P.Ordinary) :
    ∀ P ∈ (testList b).oscillatorTests, P.Model :=
  (testList_of_ordinary b h).oscillatorModel

end Actual

end BMSZ.Theory.GoodIntegral
