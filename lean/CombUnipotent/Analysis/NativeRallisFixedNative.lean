import CombUnipotent.Analysis.NativeRallisFixedComparison
import CombUnipotent.Analysis.NativeRallisFixedFactors

/-! # The full doubling theorem on every fixed splitting -/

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
namespace Fixed

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Fixed s xs q A U R)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1800000 in
theorem theorem_7_12
    (a : Contragredient Z.block.source π σ B) (hπ : Genuine A.native.defining π)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ) :
    Nonempty (Z.family.Iterates π B μ) ∧
      (∀ (T : Z.family.Iterates π B μ) i, Z.family.Doubled i (T i)) ∧
      ∃ Y : Characters s → Sections U,
        (∀ j, InducedCharts π σ Z.chart (Z.factors.ψ j) (Y j)) ∧
        (∀ j, Z.family.IntegralData π B (Z.series j) (Y j)) ∧
        (s ≠ .Cstar → ∀ T : Z.family.Iterates π B μ, Z.family.InducedSum T Y) ∧
        ∀ (hc : s = .Cstar) (T : Z.family.Iterates π B μ),
          ThirdQuotient (piAct (Z.family.output T)) (Y (SiegelFactors.first s)).τ
            (piAct fun j ↦ ⇑((Z.lower hc).lifts π j)) :=
  Z.compare_sections Z.factors.natural Z.factors.normalized a hπ hb hμ

end Fixed
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
