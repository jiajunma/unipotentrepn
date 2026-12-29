import CombUnipotent.Analysis.NativeRallisSequence

/-!
# Simultaneous comparison for the same normalized sections

Choose both systems of section spaces first. Apply the two forms of
the star product comparison to them, using ordinary duality for just
the given positive scalar pairs and the one large group.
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

include r hb hμ
theorem compare_induction (d : P.Rallis) (a : ∀ hc : P.s = .Cstar, Strict P (LowerFamily.Z P hc)) :
    Nonempty (P.family.Iterates π B μ) ∧
    (∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i)) ∧
    ∃ Y, OnParabolic P π σ Y ∧
      (∀ j, P.family.IntegralData π B (P.factors.series j) (Y j)) ∧
      (P.s ≠ .Cstar → ∀ T : P.family.Iterates π B μ, P.family.InducedSum T Y) ∧
      ∀ hc : P.s = .Cstar, (Y (SiegelFactors.first P.s)).Generated →
        ResidualQuotient P π B μ (LowerFamily.Z P hc) (Y (SiegelFactors.first P.s)) := by
  obtain ⟨e,b⟩ := double_integrals P r.strong hb hμ
  obtain ⟨Y,t,p⟩ := normalized_sections P r hb hμ
  refine ⟨e,b,Y,t,p,fun hn T ↦ induced_direct P r.strong hb hμ d T hn Y p,?_⟩
  intro hc gen T
  let i := SiegelFactors.first P.s
  exact induced_residual P r.strong hb hμ T hc (LowerFamily.Z P hc) (a hc) (Y i) (p i) gen

theorem theorem_7_12 {D : LocalData} [LocalAssumptions D] (m : LowerPairs P D)
    (t : CW.Images.Ordinary.characters P.R ∈ D.characters P.R.G) :
    Nonempty (P.family.Iterates π B μ) ∧
    (∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i)) ∧
    ∃ Y, OnParabolic P π σ Y ∧
      (∀ j, P.family.IntegralData π B (P.factors.series j) (Y j)) ∧
      (P.s ≠ .Cstar → ∀ T : P.family.Iterates π B μ, P.family.InducedSum T Y) ∧
      ∀ hc : P.s = .Cstar, (Y (SiegelFactors.first P.s)).Generated →
        ResidualQuotient P π B μ (LowerFamily.Z P hc) (Y (SiegelFactors.first P.s)) :=
  compare_induction P r hb hμ (decompose P m t) (fun hc ↦ lemma_7_9_d P hc m t)

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
