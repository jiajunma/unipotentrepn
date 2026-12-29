import CombUnipotent.Analysis.NativeRallisDenseRows

/-!
# From the sum on actual second quotients to the two measured equalities

Both readings are constructed first on one iteration. Exactness of the
comparison then transports the result to any iteration of the two integrals.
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


def TotalReading (π : P.A.G →* (E →L[ℂ] E)) (B : Pairing E H) (μ : ℝ) (v : MarkedCycle) : Prop :=
  ∀ (T : P.family.Iterates π B μ) (b : Cases P.s P.xs → MarkedCycle),
    (∀ i, secondClass P T i (b i)) →
      ∑ i, MYD.forget (b i) = ∑ i, predicted P v i

omit [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [IsUniformAddGroup H] [PolynormableSpace ℂ H] [FirstCountableTopology H]
  [T2Space H] [CompleteSpace H] in
include hv in
theorem total_of_measurements (u : TotalReading P π B μ v)
    {a b : Signs × Bool → Three} (m : P.family.Measurements π B μ v a b) :
    Total P.s P.xs P.q v b := by
  choose T _ h using m
  have ht := u T (fun i ↦ (b i.val).integral) (fun i ↦ (h i).integral)
  rw [predicted_sum P hv] at ht
  unfold Total
  rw [← Finset.sum_attach]
  exact ht

include r hb hμ hv in
omit [T2Space E] [CompleteSpace E] [PolynormableSpace ℂ H]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem outputs_of_total (u : TotalReading P π B μ v) (geo : P.family.UpperBounds π B μ v) :
    (∃ a b, P.family.Measurements π B μ v a b ∧
        SectionTen.Equalities P.s P.xs P.q v a b) ∧ P.family.Outputs π B μ v := by
  obtain ⟨a,b,m,T,_⟩ := P.family.measure_all P.setup hv r.strong hb hμ geo
  have e := Tests.conclude T P.setup hv (total_of_measurements P hv u m)
  refine ⟨⟨a,b,m,e⟩,fun i ↦ ?_⟩
  obtain ⟨hn,ht⟩ := (P.family.d i).estimates (P.family.γ i) (P.family.phase i)
    (Margins.of_split (P.family.split P.setup hv i) hμ) r.strong hb
  obtain ⟨ha,hb'⟩ := e i.val i.property
  exact ⟨hn,fun Z ↦ ⟨ht Z,(P.family.d i).achieve (P.family.γ i) (m i) ha hb'
    (geo i) Z (ht Z).1⟩⟩

include r hb hμ hv in
theorem total_direct (a : sourceRanks P π v) (w : ParabolicTransfer P π σ)
    (hn : P.s ≠ .Cstar)
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2)))) :
    TotalReading P π B μ v :=
  fun T b h ↦ sum_dense P r hb hμ hv a w hn hA T _ (fun i ↦ forget_output P T i (b i) (h i))

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
