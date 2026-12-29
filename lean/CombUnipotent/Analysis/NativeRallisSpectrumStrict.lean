import CombUnipotent.Analysis.NativeRallisSpectrumImages

/-! # Reduction of the strict C-star sequence to one bounded order of compact multipliers -/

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

set_option maxHeartbeats 600000 in
theorem strict_of_synthesis
    (hd : Synthesis (SiegelResidual.chart P.factors)
      (E.picture (SiegelResidual.chart P.factors) hc (P.factors.natural _))
      (E.compactTypes (SiegelResidual.chart P.factors) hc (P.factors.natural _)))
    (u : ∀ i, Copy P.factors i) :
    P.Rallis ∧ Strict P (LowerFamily.Z P hc) := by
  let S := SiegelResidual.chart P.factors
  let D := E.picture S hc (P.factors.natural _)
  let C := E.compactTypes S hc (P.factors.natural _)
  let H := E.adapted D (E.polynomial_coordinates S hc (P.factors.natural _))
  have h₀ := E.standard P.factors.chart
  have hg : D.Arcs := H.arcs P.setup hc (SiegelTube.parameter P hc).2
    (P.factors.natural _) fun i c ↦ ⟨H.realize h₀ (P.family.phase P.factors.k).large i c⟩
  have hr := D.congruence_rows (H.congruences h₀)
  obtain ⟨_,⟨B⟩⟩ := Directional.reciprocal_exists S (P.factors.natural _).continuous
  obtain ⟨a,b,ha,hb,_,_,h⟩ := ScalarAdjoint.two_operators P hc B u
  have hi := images S B D C P.setup hc (SiegelTube.parameter P hc).2 (P.factors.natural _)
    hg hr (CW.factor_module P.factors) hd a b ha hb
  exact h hi.1 (.inr hi.2)
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
