import CombUnipotent.Homogeneous.DoubleRankSectionSum

/-! # The geometric comparison on the genuine summand of a mixed input -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical TensorProduct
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
open BMSZ.Homogeneous (geometricSum geometricSum_assigned)

attribute [local instance] Deck.count_sub Deck.uniform_sub
include c hb hμ

set_option maxHeartbeats 1400000 in
/-- The integrals are those of the unprojected module. The flag
and both geometric lifts use its genuine summand. -/
theorem geometric_mixed
    (a : sourceClass Z.normalizedProblem (Deck.action Z.block.source π) v)
    (t : OnParabolic Z.normalizedProblem (Deck.action Z.block.source π)
      (Deck.action Z.block.source σ) Y)
    (T : Z.normalizedProblem.family.Iterates π B μ)
    (b : Cases s xs → MarkedCycle) (hx : ∀ i, secondClass Z.normalizedProblem T i (b i))
    (h938 : ∀ j, Z.normalizedProblem.family.W.has (Y j).τ (InducedWeak s xs q v)) :
    ∑ i, MYD.forget (b i) = doubleFactor s • InducedWeak s xs q v ∧
    ∀ {F : Layers A.V (Deck.space π)} (g : Layers.Good (A.native.paths Z.block.source.finite)
      A.native.K.subtype (⇑(Deck.action Z.block.source π)) F),
      (1 : ℂ) ⊗ₜ[ℤ] (∑ i, MYD.forget (b i)) =
        geometricSum Z.setup Z.left Z.right Z.block.source g.compact := by
  let P := Z.normalizedProblem
  have : CompleteSpace (Deck.space π) := (Deck.closed Z.block.source π).isComplete.completeSpace_coe
  have : CompleteSpace (Deck.space σ) := (Deck.closed Z.block.source σ).isComplete.completeSpace_coe
  obtain ⟨c',_,_,hb'⟩ := Deck.reduction Z.block.source c hb
  obtain ⟨T'⟩ := (double_integrals P c'.left.strong hb' hμ).1
  exact Z.lemma_10_6_geometric c' hb' hμ a t T' b
    (fun i ↦ (Deck.second_class P c.pairing T T' i (b i)).mp (hx i)) h938

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
