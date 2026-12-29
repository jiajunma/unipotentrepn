import CombUnipotent.Analysis.NativeRallisRealRanked

/-!
# The actual weak sum and the measured triples from the real cycle input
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
  {μ : ℝ} (r : SmoothPair A π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

include r hb hμ hv

theorem total_real (a : sourceRanks Z.normalizedProblem π v) (w : Z.RealInduction π σ)
    (h : ∀ hc, Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc)) :
    TotalReading Z.normalizedProblem π B μ v :=
  total_of_ranks Z.normalizedProblem r hb hμ hv a (Z.of_real_induction r hb hμ w) h
    (Z.diagrams.filtered xs)

theorem measured_real (a : sourceRanks Z.normalizedProblem π v) (w : Z.RealInduction π σ)
    (h : ∀ hc, Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc))
    (geo : Z.normalizedProblem.family.UpperBounds π B μ v) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) := by
  let P := Z.normalizedProblem
  obtain ⟨hx,hy⟩ := outputs_of_total P r hb hμ hv (Z.total_real r hb hμ hv a w h) geo
  exact ⟨hx,hy,double_integrals P r.strong hb hμ⟩

theorem marked_real (a : markedSource Z.normalizedProblem π v) (w : Z.RealInduction π σ)
    (h : ∀ hc, Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc)) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) := by
  let P := Z.normalizedProblem
  have hr : sourceRanks P π v := ranks _ (source_assignment P r a)
  exact Z.measured_real r hb hμ hv hr w h (cycle_bounds P Z.diagrams.readings a B μ)

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
