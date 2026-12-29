import CombUnipotent.Analysis.NativeRallisQuotientSum
import CombUnipotent.Analysis.NativeRallisDeckMeasured
import CombUnipotent.Analysis.NativeRallisDeckBounded

/-! # Measured second classes and the normalized sections of the projected pair -/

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
  {μ : ℝ} (c : Contragredient Z.block.source π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  {Y : Characters s → Sections U}

open Theory.LeviExtension

open Quotients

attribute [local instance] Deck.count_sub Deck.uniform_sub

include c hb hμ

set_option maxHeartbeats 1200000 in
/-- A power bound for the source suffices for existence of the
second classes on the original integrals, for both central signs.
The sum is read on any normalized model of the genuine summand. -/
theorem mixed_measurements
    (a : Boundary.Supported Z.block.source (DualPart.momentDescent xs (q.1+q.2)) π)
    (T : Z.normalizedProblem.family.Iterates π B μ) :
    let P := Z.normalizedProblem
    ∃ b : Cases s xs → MarkedCycle, (∀ i, secondClass P T i (b i)) ∧
      ∀ Y : Characters s → Sections U, OnParabolic P (Deck.action Z.block.source π) (Deck.action Z.block.source σ) Y →
        ∃ y : Characters s → SYD.Cycle,
          (∀ j, P.family.W.has (Y j).τ (y j)) ∧ ∑ i, MYD.forget (b i) = ∑ j, y j := by
  let P := Z.normalizedProblem
  have : CompleteSpace (Deck.space π) := (Deck.closed Z.block.source π).isComplete.completeSpace_coe
  have : CompleteSpace (Deck.space σ) := (Deck.closed Z.block.source σ).isComplete.completeSpace_coe
  obtain ⟨F,f,_,h⟩ := a
  obtain ⟨v,hv,_⟩ := Deck.projected_class Z.block.source c.left f h
  obtain ⟨c',_,_,hb'⟩ := Deck.reduction Z.block.source c hb
  obtain ⟨T'⟩ := (double_integrals P c'.left.strong hb' hμ).1
  obtain ⟨b,hb'',_⟩ := Z.second_classes c' (v := v) hv T'
  refine ⟨b,fun i ↦ (Deck.second_class P c.pairing T T' i (b i)).mpr (hb'' i),?_⟩
  exact fun _ t ↦ Z.assigned_section_sum c' hb' hμ (v := v) hv t T' b hb''

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
