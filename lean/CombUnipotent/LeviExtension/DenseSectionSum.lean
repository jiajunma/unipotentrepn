import CombUnipotent.LeviExtension.SectionClasses
import CombUnipotent.Analysis.NativeRallisDenseFormula

/-! # The second quotients and the sum of actual normalized inductions -/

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

set_option maxHeartbeats 1200000 in
include r hb hμ in
omit [T2Space E] [CompleteSpace E] [PolynormableSpace ℂ H]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- The dense comparison in Theorem 7.12 identifies the sum on all second
quotients with the sum of the actual normalized section classes. -/
theorem dense_section_sum
    (p : ∀ j, P.family.IntegralData π B (P.factors.series j) (Y j))
    (m : ∀ j, P.family.W.has (Y j).τ (y j))
    (hn : P.s ≠ .Cstar)
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2))))
    (T : P.family.Iterates π B μ) (b : Cases P.s P.xs → SYD.Cycle)
    (hx : ∀ i, P.family.W.has (P.family.output T i) (b i)) :
    ∑ i, b i = ∑ j, y j := by
  obtain ⟨f,hi,hd,he⟩ := dense_upper P hn
  obtain ⟨d,h₁,h₂,h₃⟩ := P.family.star_dense (Y := Y) (L := P.factors.series) T P.setup r.strong hb hμ p f hi hd he
  choose _ Q _ using p
  let : ∀ i, UniformSpace (P.family.OutputSpace T i) := P.family.outUniform T
  let : ∀ i, IsUniformAddGroup (P.family.OutputSpace T i) := P.family.outGroup T
  let : ∀ i, CompleteSpace (P.family.OutputSpace T i) := P.family.outComplete T
  let : ∀ i, FirstCountableTopology (P.family.OutputSpace T i) :=
    fun i ↦ first_quotient (T i).I.left.form.ker
  let : ∀ i, PolynormableSpace ℂ (P.family.OutputSpace T i) :=
    fun i ↦ polynormable_quotient (T i).I.left.form.ker
  exact sum_section_classes (Y := Y) (β := y) (X := ∀ i, P.family.OutputSpace T i)
    (t := piAct (P.family.output T)) Q hA (P.family.W.sum hx) m
    (fun x ↦ continuous_pi fun i ↦ P.family.output_strong T i (x i)) h₁ h₂ h₃

end BMSZ.Theory.LeviExtension
