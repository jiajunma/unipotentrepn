import CombUnipotent.Analysis.NativeRallisOutputImages
import CombUnipotent.Analysis.NativeRallisResidualClosed

/-! # The smooth comparison of the two lift orders with actual residual cokernel -/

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


namespace Rows

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
    (Z : Rows s xs q A U R)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
theorem theorem_7_12_cw :
    let P := Z.normalizedProblem
    ∀ {E H : Type}
      [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
      [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
      [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
      [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
      {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)} {B : Pairing E H},
      Contragredient Z.block.source π σ B → SmoothPair P.A π σ B →
      Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B →
      -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ →
      Nonempty (P.family.Iterates π B μ) ∧
      (∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i)) ∧
      ∃ Y, OnParabolic P π σ Y ∧
        (∀ j, P.family.IntegralData π B (P.factors.series j) (Y j)) ∧
        (P.s ≠ .Cstar → ∀ T : P.family.Iterates π B μ, P.family.InducedSum T Y) ∧
        ∀ hc : P.s = .Cstar,
          ResidualQuotient P π B μ (LowerFamily.Z P hc) (Y (SiegelFactors.first P.s)) := by
  intro P E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ π σ B a r hb hμ
  obtain ⟨d,b⟩ := RallisRange.decomposition P
  obtain ⟨e,hi⟩ := double_integrals P r.strong hb hμ
  obtain ⟨Y,t,p⟩ := normalized_sections P r hb hμ
  refine ⟨e,hi,Y,t,p,fun hn T ↦ induced_direct P r.strong hb hμ d T hn Y p,?_⟩
  intro hc T
  let j := SiegelFactors.first P.s
  exact induced_residual_closed P r.strong hb hμ T hc (LowerFamily.Z P hc) (b hc) (Y j)
    (p j) (sum_images P.family T (P.factors.natural j) (t j) a.left (Z.output_cw a T))

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
