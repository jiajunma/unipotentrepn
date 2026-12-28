import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryTransfer
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryList

/-! # A single normalized oscillator and the original family of tests -/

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



theorem Criterion.finite {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
    (h : Criterion Ω) : FiniteHowe Ω := by
  unfold Criterion at h
  split at h
  · exact h.1
  obtain ⟨hl,hu,⟨T⟩⟩ := h
  exact ⟨hl,T.finite,hu⟩

namespace Problem

variable {P : Problem}

/-- One model suffices. The other choices of polarization and compatible
standard splitting are compared using the normalized oscillator. -/
theorem ordinary_iff :
    P.Ordinary ↔ ∃ W : OscillatorChoice.Standard P.R P.S, FiniteHowe W.Ω := by
  constructor
  · intro h
    obtain ⟨n,Ω,⟨d⟩,hn⟩ := P.r.oscillator P.s P.appears.matching
    exact ⟨⟨n,Ω,d,P.r,P.s,hn⟩,h n Ω d hn⟩
  rintro ⟨W,hw⟩ n Ω d hn
  let V : OscillatorChoice.Standard P.R P.S := ⟨n,Ω,d,P.r,P.s,hn⟩
  obtain ⟨T,_,h⟩ := W.equivalent V P.appears.matching
  exact OrdinaryTransfer.transfer T h hw

theorem Model.ordinary (h : P.Model) : P.Ordinary := by
  obtain ⟨n,Ω,⟨d⟩,hn,hc⟩ := h
  exact ordinary_iff.mpr ⟨⟨n,Ω,d,P.r,P.s,hn⟩,hc.finite⟩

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

theorem ordinary_models_iff :
    (∀ P ∈ (testList b).oscillatorTests, P.Model) ↔
      (∀ P ∈ (testList b).oscillatorTests, P.Ordinary) :=
  ⟨fun h P hp ↦ (h P hp).ordinary,restore_models b⟩

theorem ordinary_list_iff :
    LocalAssumptions (testList b) ↔
      (∀ P ∈ (testList b).oscillatorTests, P.Ordinary) :=
  ⟨fun h ↦ (ordinary_models_iff b).mp h.oscillatorModel,testList_of_ordinary b⟩

end Actual

end BMSZ.Theory.GoodIntegral
