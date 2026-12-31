import CombUnipotent.Analysis.NativeRallisWeak

/-! # The weak equality on the prescribed rows at ordinary convergence -/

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

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Rows s xs q A U R) [Fact (LocalData.CharacterIndependentOn Z.support)]

theorem weak_comparison :
    let P := Z.normalizedProblem
    ∀ {E H : Type}
      [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
      [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
      [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
      [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
      {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)}
      {B : Pairing E H} {v : MarkedCycle},
      SmoothPair P.A π σ B →
      Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B →
      -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ →
      v ∈ fibreSpan P.s.dual (DualPart.momentDescent P.xs (P.q.1+P.q.2)) P.q →
      sourceClass P π v → ParabolicTransfer P π σ →
      P.family.UpperBounds π B μ v →
      Nonempty (P.family.Iterates π B μ) ∧
      ∀ T : P.family.Iterates π B μ, (∀ i, P.family.Doubled i (T i)) ∧
        ∃ b : Cases P.s P.xs → MarkedCycle, (∀ i, secondClass P T i (b i)) ∧
          (∑ i with ordinary P i, MYD.forget (b i) =
            ∑ i with ordinary P i, predicted P v i) ∧
          (P.s = .C ∨ P.s = .M → ∀ i, MYD.forget (b i) = predicted P v i) := by
  intro P E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ π σ B v r hb hμ hv a w g
  exact witnessed_weak P r hb hμ hv a w Z.decomposition Z.strict
    (Z.diagrams.filtered xs) g

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
