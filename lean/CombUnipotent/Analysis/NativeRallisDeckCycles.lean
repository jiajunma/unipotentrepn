import CombUnipotent.Analysis.NativeRallisDeckMarked
import CombUnipotent.Analysis.NativeRallisCyclesNative

/-! # Recovery of the source sign in the measured doubling formula -/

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
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

include c hb hμ hv

theorem lemma_10_6_of_class (a : sourceClass Z.normalizedProblem π v) (w : Z.RealInduction π σ)
    (T : Z.normalizedProblem.family.Iterates π B μ)
    (b : Cases s xs → MarkedCycle) (hx : ∀ i, secondClass Z.normalizedProblem T i (b i))
    (hg : s = .C ∨ s = .M → Z.normalizedProblem.family.UpperBounds π B μ v) :
    let P := Z.normalizedProblem
    (∑ i with ordinary P i, MYD.forget (b i) =
        ∑ i with ordinary P i, predicted P v i) ∧
      (s = .C ∨ s = .M → ∀ i, MYD.forget (b i) = predicted P v i) := by
  have hπ := Deck.genuine_of_class Z.block.source c.left a
  exact Z.lemma_10_6_weak_native c hπ hb hμ hv (ranks _ a) w T b hx hg

theorem lemma_10_6_on_orbit
    (a : onOrbit Z.block.source (DualPart.momentDescent xs (q.1+q.2)) π v) (w : Z.RealInduction π σ) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) := by
  have hπ := Deck.genuine_of_orbit _ c.left a
  exact Z.lemma_10_6_measured_native c hπ hb hμ hv ⟨Weak.compact_admits c.left.strong, a⟩ w

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
