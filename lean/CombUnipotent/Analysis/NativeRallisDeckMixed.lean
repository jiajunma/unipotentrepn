import CombUnipotent.Analysis.NativeRallisDeckCycles
import CombUnipotent.Analysis.NativeRallisDeckOutputs

/-! # The weak doubling equality with mixed central characters -/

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

attribute [local instance] Deck.count_sub Deck.uniform_sub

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
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (a : sourceRanks Z.normalizedProblem (Deck.action Z.block.source π) v)
  (w : Z.RealInduction (Deck.action Z.block.source π) (Deck.action Z.block.source σ))

include c hb hμ hv a w

theorem mixed_total : TotalReading Z.normalizedProblem π B μ v := by
  have : CompleteSpace (Deck.space π) := (Deck.closed Z.block.source π).isComplete.completeSpace_coe
  have : CompleteSpace (Deck.space σ) := (Deck.closed Z.block.source σ).isComplete.completeSpace_coe
  obtain ⟨c',hπ,_,hb'⟩ := Deck.reduction Z.block.source c hb
  obtain ⟨r⟩ := SourceNorms.smooth_pair c' hπ
  obtain ⟨T'⟩ := (double_integrals Z.normalizedProblem c'.left.strong hb' hμ).1
  intro T b hx
  exact Z.total_real r hb' hμ hv a w (RallisRange.decomposition Z.normalizedProblem).2 T' b
    (fun i ↦ (Deck.second_class Z.normalizedProblem c.pairing T T' i (b i)).mp (hx i))

theorem lemma_10_6_mixed
    (T : Z.normalizedProblem.family.Iterates π B μ) (b : Cases s xs → MarkedCycle)
    (hx : ∀ i, secondClass Z.normalizedProblem T i (b i))
    (hg : s = .C ∨ s = .M → ∀ i, MYD.forget (b i) ≤ predicted Z.normalizedProblem v i) :
    let P := Z.normalizedProblem
    (∑ i with ordinary P i, MYD.forget (b i) = ∑ i with ordinary P i, predicted P v i) ∧
      (s = .C ∨ s = .M → ∀ i, MYD.forget (b i) = predicted P v i) :=
  separate_terms Z.normalizedProblem v (fun i ↦ MYD.forget (b i))
    (Z.mixed_total c hb hμ hv a w T b hx) hg

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
