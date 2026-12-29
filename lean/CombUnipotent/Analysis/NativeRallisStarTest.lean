import CombUnipotent.Analysis.NativeRallisStarLift

/-! # The integral functional on continuous functions in the compact model -/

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


open MeasureTheory
theorem compact_functionals {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (dk : Measure K) [IsFiniteMeasure dk]
    {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] (l : W →L[ℂ] C(K,ℂ)) :
    ∃ φ : C(K,ℂ) →L[ℂ] (W → ℂ), ∀ f w,
      φ f w = ∫ a, f a * l w a ∂dk := by
  have t := scalar_pair (ContinuousLinearMap.id ℂ C(K,ℂ)) l
  have h (w : W) : Continuous fun f : C(K,ℂ) ↦ t.form dk f w := by
    have hc := (t.continuous_form dk).comp
      ((continuous_id (X := C(K,ℂ))).prodMk (continuous_const (y := w)))
    exact hc
  let r (w : W) : C(K,ℂ) →L[ℂ] ℂ := ⟨(t.form dk).flip w,h w⟩
  exact ⟨ContinuousLinearMap.pi r,fun _ _ ↦ rfl⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
