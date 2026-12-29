import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryRows
import CombUnipotent.Theory.GoodIntegralActualPairEquiv

/-! # The original upper test list from the prescribed ordinary Howe pairs -/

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

def ordinaryDiagram (i : Index (forms b).stages)
    (h : ∀ k, ((initial b i).problem k).Ordinary) :
    OscillatorChoice.Input (forms b).stages i.p i.hd :=
  ⟨_,_,(initial b i).ordinary h,selected_eq _⟩

def ordinaryFlag (i : Index (forms b).stages)
    (h : ∀ k, ((initial b i).problem k).Ordinary) : Flag i :=
  let a := ordinaryDiagram b i h
  let P := program (forms b).stages i.p i.hd
  ⟨a,picked P,a.Z.family.coordinates (picked P) P.setup P.member⟩

theorem upper_of_ordinary (i : Index (forms b).stages)
    (h : ∀ k, ((initial b i).problem k).Ordinary) :
    ∀ k, ((initial b i).problem k).Model := by
  intro k
  exact OrdinaryFlag.model (ordinaryFlag b i h).problem k ((initial b i).problem k).appears

theorem tests_of_ordinary (h : ∀ p ∈ Problems b, p.Ordinary) : Tests b :=
  fun i ↦ upper_of_ordinary b i (fun k ↦ h _ ⟨i,k,rfl⟩)

theorem ordinaryFlag_eq (h : ∀ p ∈ Problems b, p.Ordinary) (u : Tests b)
    (i : Index (forms b).stages) :
    ordinaryFlag b i (fun k ↦ h _ ⟨i,k,rfl⟩) = standard b u i := rfl

end Actual

end BMSZ.Theory.GoodIntegral
