import CombUnipotent.LeviExtension.LiftFinite
import CombUnipotent.LeviExtension.WeakFinite

/-! # Reading the individual normalized summands -/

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

variable {U : ClassicalGroup} {J : Type} [Fintype J] {Y : J → Sections U}
    {X : Type} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [FirstCountableTopology X] [CompleteSpace X] [PolynormableSpace ℂ X]
    {t : U.G → X →L[ℂ] X}

variable (D : U.CoverData) (xs : DualPart) {a : SYD.Cycle}

set_option maxHeartbeats 650000 in
/-- Transfer an arbitrary bound on the direct sum to each normalized
summand using projection and compact finite lifting. -/
theorem project_section_readings
    (h : (Weak.actual D xs).has t a)
    (Q : ∀ j, (Y j).Dual) (hc : ∀ x, Continuous fun g ↦ t g x)
    {d : X →L[ℂ] (∀ j, (Y j).X)} (hi : Function.Injective d) (hd : DenseRange d)
    (he : ∀ g x, d (t g x) = piAct (fun j a ↦ (Y j).τ a) g (d x))
    (j : J) (b : Differential (U.native.paths D.finite) (Y j).τ)
    (hg : InductionStep.Genuine U.native.defining (Y j).τ)
    (hs : ∀ y, Continuous fun g ↦ (Y j).τ g y) :
    ∃ z, (Weak.actual D xs).has (Y j).τ z := by
  let p := (ContinuousLinearMap.proj j : (∀ i, (Y i).X) →L[ℂ] (Y j).X).comp d
  have hp (g x) : p (t g x) = (Y j).τ g (p x) := congrFun (he g x) j
  have hy : ∀ y, FiniteOrbit U.native.K.subtype (Y j).τ y →
      ∃ x, FiniteOrbit U.native.K.subtype t x ∧ p x = y :=
    lift_finite_section Q hc hi hd he j
  exact weak_of_finite D xs (p := p) (r := (Y j).τ) h b hg hs hp hy

end BMSZ.Theory.LeviExtension
