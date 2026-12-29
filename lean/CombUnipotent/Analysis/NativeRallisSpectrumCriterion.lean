import CombUnipotent.Analysis.NativeRallisSpectrumRealization

/-! # The diagonal compact rotation criterion for the strict sequence -/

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

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum

variable (P : SiegelProblem) (hc : P.s = .Cstar)
    (E : Tube.GradeBasis P.R (P.xs.sum/2))

theorem strict_of_modes
    (hD : Modes (SiegelResidual.chart P.factors)
      (E.picture (SiegelResidual.chart P.factors) hc (P.factors.natural _))
      (E.compactTypes (SiegelResidual.chart P.factors) hc (P.factors.natural _)))
    (u : ∀ i, Copy P.factors i) :
    P.Rallis ∧ Strict P (LowerFamily.Z P hc) :=
  strict_of_synthesis P hc E
    (synthesis _ (P.factors.natural _).continuous (CW.factor_module P.factors)
      (SiegelTube.parameter P hc).1 _ _
      (E.via (SiegelResidual.chart P.factors) hc (P.factors.natural _)) hD) u
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
