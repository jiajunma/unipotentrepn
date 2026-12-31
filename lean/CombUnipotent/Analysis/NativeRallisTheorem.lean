import CombUnipotent.Analysis.NativeRallisDoubling

/-!
# The doubling theorem under independence of characters

The exterior system of blocks is fixed first. The same section models,
quotient maps and integral tests apply to all the upper signatures and
both determinant choices, before any geometric interpretation of a lift.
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

namespace Rows

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
    (Z : Rows s xs q A U R) [Fact (LocalData.CharacterIndependentOn Z.support)]

theorem doubling :
    let P := Z.normalizedProblem
    ∀ {E H : Type}
      [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
      [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
      [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
      [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
      {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)} {B : Pairing E H},
      SmoothPair P.A π σ B →
      Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B →
      -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ →
      Nonempty (P.family.Iterates π B μ) ∧
      (∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i)) ∧
      ∃ Y, OnParabolic P π σ Y ∧
        (∀ j, P.family.IntegralData π B (P.factors.series j) (Y j)) ∧
        (P.s ≠ .Cstar → ∀ T : P.family.Iterates π B μ, P.family.InducedSum T Y) ∧
        ∀ hc : P.s = .Cstar, (Y (SiegelFactors.first P.s)).Generated →
          ResidualQuotient P π B μ (LowerFamily.Z P hc) (Y (SiegelFactors.first P.s)) := by
  intro P E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ π σ B r hb hμ
  exact compare_induction P r hb hμ Z.decomposition Z.strict

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
