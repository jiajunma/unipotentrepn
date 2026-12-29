import CombUnipotent.Analysis.NativeRallisTheorem
import CombUnipotent.Analysis.IntegralCycleFamilyCompletionSeries
import CombUnipotent.Analysis.IntegralCycleFamilyWavefront
import CombUnipotent.Analysis.IntegralTenActualOutputs

/-!
# The two geometric bounds on the actual family

A single filtration on the source supplies the bounds on each real form
and each determinant twist. The hypothesis on the marking in this step
is the multiplicity-free one used for the induction in Section 10.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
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
namespace RallisRange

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

def markedSource (π : P.A.G →* (E →L[ℂ] E)) (v : MarkedCycle) : Prop :=
  Layers.Admits P.A.dk P.A.native.K.subtype π ∧
    onOrbit (P.family.phase P.factors.k).source
      (DualPart.momentDescent P.xs (P.q.1+P.q.2)) π v

omit [T2Space E] [CompleteSpace E] [IsUniformAddGroup H] [PolynormableSpace ℂ H]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem cycle_bounds (hr : FixedReadings P.family) (a : markedSource P π v)
    (B : Pairing E H) (μ : ℝ) : P.family.UpperBounds π B μ v :=
  FamilyBounds.family P.family _ P.setup (tests_of_ambient _ (ambient_tests P))
    (fixed_readings _ hr) a.1 a.2 B μ

include r in
omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem source_assignment (a : markedSource P π v) :
    (assignment (P.family.phase P.factors.k).source
      (DualPart.momentDescent P.xs (P.q.1+P.q.2))).has π v :=
  interpreted _ _ r.strong a.1 a.2

include r hv in
omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem induced_cycle (a : markedSource P π v)
    {Y : Sections P.U} (w : RealTransfer P.factors.chart (⇑π) (⇑Y.τ)) :
    P.family.W.has Y.τ (InducedWeak P.s P.xs P.q v) :=
  from_actual P.factors.chart P.setup hv (source_assignment P r a) w

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
