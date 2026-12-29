import CombUnipotent.Analysis.NativeRallisDenseOutput
import CombUnipotent.Analysis.NativeRallisDenseUpper
import CombUnipotent.Analysis.NativeRallisDenseSections

/-! # The direct weak sum needs only the dense version of Lemma 7.9 -/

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

set_option maxHeartbeats 1200000 in
include r hb hμ hv in
theorem sum_dense (a : sourceRanks P π v) (w : ParabolicTransfer P π σ)
    (hn : P.s ≠ .Cstar)
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2))))
    (T : P.family.Iterates π B μ) (b : Cases P.s P.xs → SYD.Cycle)
    (hx : ∀ i, P.family.W.has (P.family.output T i) (b i)) :
    ∑ i, b i = ∑ i, predicted P v i := by
  obtain ⟨Y,ht,p⟩ := normalized_sections P r hb hμ
  obtain ⟨f,hi,hd,he⟩ := dense_upper P hn
  obtain ⟨d,h₁,h₂,h₃⟩ := P.family.star_dense T P.setup r.strong hb hμ p f hi hd he
  choose _ Q _ using p
  let : ∀ i, UniformSpace (P.family.OutputSpace T i) := P.family.outUniform T
  let : ∀ i, IsUniformAddGroup (P.family.OutputSpace T i) := P.family.outGroup T
  let : ∀ i, CompleteSpace (P.family.OutputSpace T i) := P.family.outComplete T
  let : ∀ i, FirstCountableTopology (P.family.OutputSpace T i) :=
    fun i ↦ first_quotient (T i).I.left.form.ker
  let : ∀ i, PolynormableSpace ℂ (P.family.OutputSpace T i) :=
    fun i ↦ polynormable_quotient (T i).I.left.form.ker
  rw [predicted_sum P hv,← characters_card P.s]
  exact Sections.sum_dense (X := ∀ i, P.family.OutputSpace T i)
    (t := piAct (P.family.output T)) Q hA (P.family.W.sum hx) (induced_ranks P hv a w ht)
    (fun x ↦ continuous_pi fun i ↦ P.family.output_strong T i (x i)) h₁ h₂ h₃

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
