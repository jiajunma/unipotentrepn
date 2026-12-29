import CombUnipotent.LeviExtension.DenseSectionSum
import CombUnipotent.LeviExtension.ResidualSectionSum
import CombUnipotent.Analysis.NativeRallisCompleteDoubling

/-! # Equality with the sum of actual sections at every normalized chart -/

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
  {Y : Characters P.s → Sections P.U} {y : Characters P.s → SYD.Cycle}

include r hb hμ in
/-- The weak classes of the individual normalized sections may
differ. Their sum agrees with that of all second quotients.
Only the type C* branch requires the lower orbit estimate. -/
theorem section_sum (a : sourceClass P π v)
    (c : OnParabolic P π σ Y) (m : ∀ j, P.family.W.has (Y j).τ (y j))
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2))))
    (T : P.family.Iterates π B μ) (b : Cases P.s P.xs → SYD.Cycle)
    (hx : ∀ i, P.family.W.has (P.family.output T i) (b i)) :
    ∑ i, b i = ∑ j, y j := by
  have z (j) : P.family.IntegralData π B (P.factors.series j) (Y j) :=
    InducedCharts.integral r P.setup hb hμ (P.factors.natural j) (P.factors.normalized j) (c j)
  by_cases hc : P.s = .Cstar
  · exact residual_section_sum P (Y := Y) (y := y) r hb hμ a z m hc ((RallisRange.decomposition P).2 hc)
      hA T b hx
  exact dense_section_sum P (Y := Y) (y := y) r hb hμ z m hc hA T b hx

end BMSZ.Theory.LeviExtension
