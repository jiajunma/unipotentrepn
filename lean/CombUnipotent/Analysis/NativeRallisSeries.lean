import CombUnipotent.Analysis.NativeRallisOpen
import CombUnipotent.Analysis.NativeRallisDoubleLift

/-!
# One system of normalized induced representations for all the characters

The parabolic comes from the chart of the comparison and the character is
the restriction of the corresponding scalar character. Both section spaces
and both integral presentations are constructed on this chart.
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

variable (P : SiegelProblem)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  (r : SmoothPair P.A π σ B)
  (hb : Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B)
  (hμ : -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ)

/-- This predicate specifies the inducing data, with both smooth duals. -/
def OnParabolic (π : P.A.G →* (E →L[ℂ] E)) (σ : P.A.G →* (H →L[ℂ] H))
    (Y : Characters P.s → Sections P.U) : Prop :=
  ∀ j, InducedCharts π σ P.factors.chart (P.factors.ψ j) (Y j)

include r hb hμ

theorem normalized_sections :
    ∃ Y, OnParabolic P π σ Y ∧
      ∀ j, P.family.IntegralData π B (P.factors.series j) (Y j) := by
  choose Y hY ht using fun j ↦ Directional.theorem_7_5 r P.setup hb hμ
    (P.factors.natural j) (P.factors.normalized j)
  exact ⟨Y,hY,ht⟩

theorem theorem_7_12_abc (d : P.Rallis) (hn : P.s ≠ .Cstar) :
    Nonempty (P.family.Iterates π B μ) ∧
    ∃ Y, OnParabolic P π σ Y ∧
      ∀ T : P.family.Iterates π B μ, P.family.InducedSum T Y := by
  obtain ⟨Y,hY,h⟩ := normalized_sections P r hb hμ
  exact ⟨(double_integrals P r.strong hb hμ).1,Y,hY,
    fun T ↦ induced_direct P r.strong hb hμ d T hn Y h⟩

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
