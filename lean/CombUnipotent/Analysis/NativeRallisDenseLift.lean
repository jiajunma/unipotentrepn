import CombUnipotent.Analysis.NativeRallisDenseFamily
import CombUnipotent.Analysis.NativeRallisDenseUpper

/-! # A direct comparison for every second integral at ordinary convergence -/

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

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
include r hb hμ in
theorem theorem_7_12_dense (hn : P.s ≠ .Cstar) :
    Nonempty (P.family.Iterates π B μ) ∧
    (∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i)) ∧
    ∃ Y, OnParabolic P π σ Y ∧
      (∀ j, P.family.IntegralData π B (P.factors.series j) (Y j)) ∧
      ∀ T : P.family.Iterates π B μ,
        Sections.DenseComparison (X := ∀ i, P.family.OutputSpace T i)
          (piAct (P.family.output T)) Y ∧
        ((∀ j, (Y j).WholeGenerated) → P.family.InducedSum T Y) := by
  obtain ⟨e,b⟩ := double_integrals P r.strong hb hμ
  obtain ⟨Y,t,p⟩ := normalized_sections P r hb hμ
  obtain ⟨f,hi,hd,he⟩ := dense_upper P hn
  refine ⟨e,b,Y,t,p,fun T ↦ ?_⟩
  have c := P.family.induction_of_dense T P.setup r.strong hb hμ p f hi hd he
  refine ⟨c,fun hg ↦ ?_⟩
  obtain ⟨d,_,_,_,_,h,_,ho⟩ := c
  obtain ⟨u,hu⟩ := ho hg
  subst d
  exact ⟨u,h⟩

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
