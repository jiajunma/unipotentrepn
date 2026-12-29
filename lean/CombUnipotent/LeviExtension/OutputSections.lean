import CombUnipotent.LeviExtension.SectionSum
import CombUnipotent.LeviExtension.WeightedOutput

/-! # Passing a lower estimate to every iteration -/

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
variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

variable {Y : Characters P.s → Sections P.U} {y : Characters P.s → SYD.Cycle}

include r hb hμ hv in
/-- The lower comparison on a single choice of normalized charts
determines the outputs for every choice of second quotient. -/
theorem outputs_from_sections (a : sourceClass P π v)
    (c : OnParabolic P π σ Y) (m : ∀ j, P.family.W.has (Y j).τ (y j))
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2))))
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (e : orbit_weight w (doubleFactor P.s • InducedWeak P.s P.xs P.q v) ≤
      orbit_weight w (∑ j, y j))
    (geo : P.family.UpperBounds π B μ v) :
    (∃ a b, P.family.Measurements π B μ v a b ∧
        SectionTen.Equalities P.s P.xs P.q v a b) ∧ P.family.Outputs π B μ v := by
  refine outputs_of_weighted P r hb hμ hv w hw ?_ geo
  intro T b hx
  rw [section_sum P r hb hμ a c m hA T b hx]
  exact e

end BMSZ.Theory.LeviExtension
