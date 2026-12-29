import CombUnipotent.LeviExtension.ProjectSections
import CombUnipotent.LeviExtension.DenseSectionSum
import CombUnipotent.Analysis.NativeRallisRealStrong
import CombUnipotent.Analysis.NativeRallisRealTarget

/-! # Weak readings on the dense normalized series -/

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
/-- Each actual normalized section inherits the doubled orbit bound
from the measured second quotients, for every dense row. -/
theorem dense_readings_on_charts (hn : P.s ≠ .Cstar)
    (D : P.U.CoverData)
    (hW : P.family.W = Weak.actual D (doubledOrbit P.s P.xs (P.q.1+P.q.2)))
    (c : OnParabolic P π σ Y)
    (db : ∀ j, Nonempty (Differential (P.U.native.paths D.finite) (Y j).τ))
    (T : P.family.Iterates π B μ) (b : Cases P.s P.xs → SYD.Cycle)
    (hx : ∀ i, P.family.W.has (P.family.output T i) (b i)) :
    ∀ j, ∃ z, P.family.W.has (Y j).τ z := by
  have p (j) : P.family.IntegralData π B (P.factors.series j) (Y j) :=
    InducedCharts.integral r P.setup hb hμ (P.factors.natural j) (P.factors.normalized j) (c j)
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
  have hc := P.family.W.sum hx
  rw [hW] at hc ⊢
  intro j
  exact project_section_readings D _ (Y := Y) (X := ∀ i, P.family.OutputSpace T i)
    (t := piAct (P.family.output T)) hc Q
    (fun x ↦ continuous_pi fun i ↦ P.family.output_strong T i (x i)) h₁ h₂ h₃ j (db j).some
    (InducedCharts.genuine (P.factors.natural j) (c j))
    (InducedCharts.strong r (P.factors.natural j) (c j))

end BMSZ.Theory.LeviExtension
