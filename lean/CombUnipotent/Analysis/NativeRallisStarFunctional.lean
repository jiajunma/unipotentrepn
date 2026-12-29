import CombUnipotent.Analysis.NativeRallisStarTest

/-! # The conjugate compact map and its continuous scalar pairing -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

namespace ScalarAdjoint
variable {R : ClassicalGroup}

variable {W V : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K]

def barMap (l : W →L[ℂ] C(K,ℂ)) : Bar W →L[ℂ] C(K,ℂ) :=
  (starL ℂ).toContinuousLinearMap.comp (l.comp ofBar)

omit [MeasurableSpace K] [OpensMeasurableSpace K] in
theorem barMap_apply (l : W →L[ℂ] C(K,ℂ)) (w : Bar W) (k : K) :
    barMap l w k = conj (l (ofBar w) k) := rfl

theorem functional [IsTopologicalAddGroup V] [IsTopologicalAddGroup W]
    (dk : Measure K) [IsFiniteMeasure dk]
    (f : V →L[ℂ] C(K,ℂ)) (l : W →L[ℂ] C(K,ℂ)) :
    ∃ B : Pairing W V, (Continuous fun z : W × V ↦ B z.1 z.2) ∧
      ∀ w v, B w v = ∫ k, f v k * l w k ∂dk := by
  have t := scalar_pair f l
  refine ⟨(t.form dk).flip,?_,fun _ _ ↦ rfl⟩
  change Continuous ((fun z : V × W ↦ t.form dk z.1 z.2) ∘ Prod.swap)
  exact (t.continuous_form dk).comp continuous_swap

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
