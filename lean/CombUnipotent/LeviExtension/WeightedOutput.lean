import CombUnipotent.LeviExtension.WeightedMeasurement

/-! # The scalar estimate on all second integral quotients -/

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

include r hb hμ hv in
omit [T2Space E] [CompleteSpace E] [PolynormableSpace ℂ H]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- It suffices to prove a weighted lower bound on the actual
second quotients. All three lifts at each stage are then determined
on every realization of the ordered pair of integrals. -/
theorem outputs_of_weighted (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (e : ∀ (T : P.family.Iterates π B μ) (b : Cases P.s P.xs → SYD.Cycle),
      (∀ i, P.family.W.has (P.family.output T i) (b i)) →
        orbit_weight w (doubleFactor P.s • InducedWeak P.s P.xs P.q v) ≤
          orbit_weight w (∑ i, b i))
    (geo : P.family.UpperBounds π B μ v) :
    (∃ a b, P.family.Measurements π B μ v a b ∧
        SectionTen.Equalities P.s P.xs P.q v a b) ∧ P.family.Outputs π B μ v := by
  obtain ⟨a,b,m,T,_⟩ := P.family.measure_all P.setup hv r.strong hb hμ geo
  have witness := m
  choose X _ g using witness
  have he := e X (fun i ↦ MYD.forget (b i.val).integral)
    (fun i ↦ forget_output P X i (b i.val).integral (g i).integral)
  have u := weighted_measurement P.setup hv a b (fun i hi ↦ (T ⟨i,hi⟩).upper) w hw he
  have eq := Tests.conclude T P.setup hv u
  refine ⟨⟨a,b,m,eq⟩,fun i ↦ ?_⟩
  obtain ⟨hn,ht⟩ := (P.family.d i).estimates (P.family.γ i) (P.family.phase i)
    (Margins.of_split (P.family.split P.setup hv i) hμ) r.strong hb
  obtain ⟨ha,hb'⟩ := eq i.val i.property
  exact ⟨hn,fun Z ↦ ⟨ht Z,(P.family.d i).achieve (P.family.γ i) (m i) ha hb'
    (geo i) Z (ht Z).1⟩⟩

end BMSZ.Theory.LeviExtension
