import CombUnipotent.Analysis.NativeRallisDenseLift
import CombUnipotent.Analysis.NativeRallisDenseScalar

/-!
# The direct rows of Theorem 7.12 without a character input

Schwartz generation can be imposed on either set of induced sections
to obtain the topological isomorphism.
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
    (Z : Rows s xs q A U R)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
theorem doubling_direct (hn : s ≠ .Cstar) :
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
        ∀ T : P.family.Iterates π B μ,
          Sections.DenseComparison (X := ∀ i, P.family.OutputSpace T i)
            (piAct (P.family.output T)) Y ∧
          ((∀ j, (P.factors.series j).WholeGenerated) ∨ (∀ j, (Y j).WholeGenerated) →
            P.family.InducedSum T Y) := by
  intro P E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ π σ B r hb hμ
  obtain ⟨h,b,Y,t,p,u⟩ := theorem_7_12_dense P r hb hμ hn
  refine ⟨h,b,Y,t,p,fun T ↦ ⟨(u T).1,?_⟩⟩
  rintro (g | g)
  · exact induced_direct P r.strong hb hμ (of_scalar_generation P hn g) T hn Y p
  exact (u T).2 g

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
