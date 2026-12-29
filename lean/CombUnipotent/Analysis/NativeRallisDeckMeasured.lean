import CombUnipotent.Analysis.NativeRallisDeckMixed

/-! # Measured doubling for a genuine orbit component in a general pair -/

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
  (w : Z.RealInduction (Deck.action Z.block.source π) (Deck.action Z.block.source σ))

include c hb hμ hv w

theorem lemma_10_6_mixed_outputs
    (a : sourceRanks Z.normalizedProblem (Deck.action Z.block.source π) v)
    (g : Z.normalizedProblem.family.UpperBounds (Deck.action Z.block.source π)
      (Deck.pair π σ B) μ v) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) := by
  have : CompleteSpace (Deck.space π) := (Deck.closed Z.block.source π).isComplete.completeSpace_coe
  have : CompleteSpace (Deck.space σ) := (Deck.closed Z.block.source σ).isComplete.completeSpace_coe
  obtain ⟨c',hπ,_,hb'⟩ := Deck.reduction Z.block.source c hb
  obtain ⟨r⟩ := SourceNorms.smooth_pair c' hπ
  let P := Z.normalizedProblem
  obtain ⟨⟨a,b,h,he⟩,out,⟨T'⟩,_⟩ :=
    Z.measured_real r hb' hμ hv a w (RallisRange.decomposition P).2 g
  have u := double_integrals P c.left.strong hb hμ
  obtain ⟨T⟩ := u.1
  exact ⟨⟨a,b,(Deck.measurements P c.pairing T T' v a b).mpr h,he⟩,
    (Deck.outputs P c.pairing c.left.strong hb hμ v).mpr out,u⟩

theorem lemma_10_6_mixed_orbit
    (a : onOrbit Z.block.source (DualPart.momentDescent xs (q.1+q.2))
      (Deck.action Z.block.source π) v) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) := by
  have : CompleteSpace (Deck.space π) := (Deck.closed Z.block.source π).isComplete.completeSpace_coe
  have : CompleteSpace (Deck.space σ) := (Deck.closed Z.block.source σ).isComplete.completeSpace_coe
  let P := Z.normalizedProblem
  have c' := Deck.contragredient Z.block.source c
  have h : markedSource P (Deck.action Z.block.source π) v :=
    ⟨Weak.compact_admits c'.left.strong, a⟩
  have hw := interpreted _ _ c'.left.strong h.1 h.2
  exact Z.lemma_10_6_mixed_outputs c hb hμ hv w (ranks _ hw)
    (cycle_bounds P Z.diagrams.readings h (Deck.pair π σ B) μ)

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
