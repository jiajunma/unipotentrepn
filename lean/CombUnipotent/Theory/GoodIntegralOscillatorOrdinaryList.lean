import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryLower
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryWitness
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryUpper

/-! # Comparing ordinary finiteness and the criterion on the indicated families -/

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
  [LocalAssumptions (core D)]

/-- The smaller list contains only full theta finiteness and Howe
uniqueness on the original normalized pairs. -/
theorem restore_models (h : ∀ P ∈ testList b, P.Ordinary) :
    ∀ P ∈ testList b, P.Model := by
  apply (test_list_iff b).mpr
  refine ⟨tests_of_ordinary b (fun P hp ↦ h P (.inl hp)),?_⟩
  intro u i hc
  exact lower_of_ordinary (standard b u i).problem hc fun hk j ↦
    h _ (.inr ⟨u,i,hc,hk,j,rfl⟩)

theorem ordinary_models_iff :
    (∀ P ∈ testList b, P.Model) ↔
      (∀ P ∈ testList b, P.Ordinary) :=
  ⟨fun h P hp ↦ (h P hp).ordinary,restore_models b⟩

end Actual

end BMSZ.Theory.GoodIntegral
