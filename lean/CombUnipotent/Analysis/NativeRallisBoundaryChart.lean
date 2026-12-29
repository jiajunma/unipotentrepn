import CombUnipotent.Analysis.NativeRallisBoundaryThird
import CombUnipotent.Analysis.NativeRallisDoublingCW
import CombUnipotent.Analysis.NativeRallisDeckCycles
import CombUnipotent.LeviExtension.SectionCriterion

/-! # The weak reading on any quaternionic induced chart -/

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

namespace Rows

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (Z : Rows s xs q A U R)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {v : MarkedCycle}
  {μ : ℝ} (c : Contragredient Z.block.source π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  {Y : Characters s → Sections U}

open Theory.LeviExtension

include c hb hμ

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Compute the class of a chosen section directly from the weak
readings of the actual second lifts. There is exactly one character.
The source multiplicities are unrestricted. -/
theorem star_chart (a : sourceClass Z.normalizedProblem π v) (hc : s = .Cstar)
    (t : OnParabolic Z.normalizedProblem π σ Y)
    (T : Z.normalizedProblem.family.Iterates π B μ) (b : Cases s xs → SYD.Cycle)
    (hx : ∀ i, Z.normalizedProblem.family.W.has (Z.normalizedProblem.family.output T i) (b i))
    (j : Characters s) :
    Z.normalizedProblem.family.W.has (Y j).τ (∑ i, b i) := by
  let P := Z.normalizedProblem
  let j₀ := SiegelFactors.first P.s
  have : Subsingleton (Characters s) := by
    rw [hc]
    exact inferInstanceAs (Subsingleton (Fin 1))
  rw [Subsingleton.elim j j₀]
  obtain ⟨r⟩ := SourceNorms.smooth_pair c (Deck.genuine_of_class Z.block.source c.left a)
  have cell := InducedCharts.integral r P.setup hb hμ (P.factors.natural j₀)
    (P.factors.normalized j₀) (t j₀)
  have hC := sum_images P.family T (P.factors.natural j₀) (t j₀) c.left (Z.output_cw c T)
  have hq := induced_residual_closed P r.strong hb hμ T hc (LowerFamily.Z P hc)
    ((RallisRange.decomposition P).2 hc) (Y j₀) cell hC
  exact Boundary.third_reading (LowerFamily.Z P hc) P.setup hc P.factors.k
    (π := π) (d := (P.family.phase P.factors.k).source) (v := v) a
    (P.family.phase P.factors.k).target (Y := Y j₀) (t := piAct (P.family.output T))
    (P.family.W.sum hx) (t j₀).weak_action ((t j₀).genuine (P.factors.natural j₀)) hq

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
