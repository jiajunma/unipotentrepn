import CombUnipotent.LeviExtension.DenseReading
import CombUnipotent.LeviExtension.WeightedOutput

/-! # Obtaining a reading without any numerical lower estimate -/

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

variable (P : SiegelProblem)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)}
  {B : Pairing E H} {v : MarkedCycle}
  (r : SmoothPair P.A π σ B)
  (hb : Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B)
  (hμ : -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ)
  (hv : v ∈ fibreSpan P.s.dual (DualPart.momentDescent P.xs (P.q.1+P.q.2)) P.q)
  {Y : Characters P.s → Sections P.U}

include r hb hμ hv in
/-- The two upper estimates suffice to put every chosen normalized
section in the domain of the weak assignment, independently of a
lower estimate. -/
theorem measured_section_readings (hn : P.s ≠ .Cstar)
    (D : P.U.CoverData)
    (hW : P.family.W = Weak.actual D (doubledOrbit P.s P.xs (P.q.1+P.q.2)))
    (c : OnParabolic P π σ Y)
    (db : ∀ j, Nonempty (Differential (P.U.native.paths D.finite) (Y j).τ))
    (geo : P.family.UpperBounds π B μ v) :
    ∀ j, ∃ z, P.family.W.has (Y j).τ z := by
  obtain ⟨_,b,m,_⟩ := P.family.measure_all P.setup hv r.strong hb hμ geo
  choose X _ g using m
  exact dense_readings_on_charts P r hb hμ hn D hW c db X
    (fun i ↦ MYD.forget (b i.val).integral)
    (fun i ↦ forget_output P X i (b i.val).integral (g i).integral)

end BMSZ.Theory.LeviExtension
