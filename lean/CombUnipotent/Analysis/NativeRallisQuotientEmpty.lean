import CombUnipotent.Analysis.NativeRallisQuotientMixed
import CombUnipotent.Analysis.NativeRallisQuotientProjected
import CombUnipotent.Analysis.NativeRallisQuotientVanishing

/-! # A zero source reading on the original module -/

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

set_option maxHeartbeats 1300000 in
/-- Lemma 10.6 when the original orbit reading is zero. The action
may contain both central signs. The result includes every first and
second triple and the separate zero on each original second quotient. -/
theorem lemma_10_6_empty (a : ranked Z.block.source (DualPart.momentDescent xs (q.1+q.2)) (⇑π) 0) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ 0 a b ∧ SectionTen.Equalities s xs q 0 a b) ∧
      P.family.Outputs π B μ 0 ∧ Nonempty (P.family.Iterates π B μ) ∧
        ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) ∧
          secondClass P T i 0 ∧ P.family.W.has (P.family.output T i) 0 := by
  let P := Z.normalizedProblem
  have : CompleteSpace (Deck.space π) := (Deck.closed Z.block.source π).isComplete.completeSpace_coe
  have : CompleteSpace (Deck.space σ) := (Deck.closed Z.block.source σ).isComplete.completeSpace_coe
  obtain ⟨c',_,_,hb'⟩ := Deck.reduction Z.block.source c hb
  have h := projected_zero Z.block.source c.left a
  obtain ⟨⟨a,b,m,he⟩,out,⟨T'⟩,_⟩ :=
    Z.lemma_10_6_zero c' hb' hμ (v := 0) h (map_zero _)
  obtain ⟨⟨T⟩,d⟩ := double_integrals P c.left.strong hb hμ
  have o := (Deck.outputs P c.pairing c.left.strong hb hμ 0).mpr out
  refine ⟨⟨a,b,(Deck.measurements P c.pairing T T' 0 a b).mpr m,he⟩,o,⟨T⟩,?_⟩
  intro S i
  have hi := ((o i).2 (S i)).2.second.integral
  have hz : secondClass P S i 0 := by
    unfold SectionTen.source at hi
    split_ifs at hi <;> simp only [map_zero] at hi <;> exact hi
  refine ⟨d S i,hz,?_⟩
  have hw := forget_output P S i 0 hz
  rwa [map_zero] at hw

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
