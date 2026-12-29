import CombUnipotent.Analysis.NativeRallisFiltered

/-! # Using the exact sequence on the image closure -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open OscillatorChoice.Rallis Family Family.SiegelFactors Directional
open Moment.Cycle.Stabilizer.FamilyBounds
open ClassicalGroup.RallisRange

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer


variable {G X Y L : Type} [Group G]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [ContinuousConstSMul ℂ Y]
  [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
  {W : WeakAC.{0} G} {α : SYD.Cycle} {C : Prop}
  {t : G → X →L[ℂ] X} {r : G →* (Y →L[ℂ] Y)} {u : G → L →L[ℂ] L}

/-- Apply a comparison depending only on the action of the closed
image, its measured weak class and the quotient map. -/
theorem use_closed_image
    (h : ∃ d : X →L[ℂ] Y,
      Function.Injective d ∧ (∀ g x, d (t g x) = r g (d x)) ∧
      ∃ m : ∀ g y, y ∈ d.range.topologicalClosure → r g y ∈ d.range.topologicalClosure,
        W.has (restricted r d.range.topologicalClosure m) α ∧
        ThirdQuotient (restricted r d.range.topologicalClosure m) r u)
    (e : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
      {p : G → V →L[ℂ] V}, W.has p α → ThirdQuotient p r u → C) :
    C := by
  obtain ⟨_,_,_,_,a,b⟩ := h
  exact e a b

end BMSZ.Theory.LeviExtension
