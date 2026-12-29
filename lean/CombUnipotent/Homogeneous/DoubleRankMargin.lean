import CombUnipotent.Homogeneous.DoubleRankCriterion

/-! # Separation of the two determinant tests after the geometric comparison -/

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

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
include c in
/-- Only the ordinary margin is summed. Separating the determinant
tests by their individual upper bounds is required just in C and M.
No induction input is needed once the total comparison is known. -/
theorem ordinary_geometric (a : sourceClass Z.normalizedProblem π v)
    (b : Cases s xs → SYD.Cycle)
    {F : Layers A.V E} (g : Layers.Good (A.native.paths Z.block.source.finite)
      A.native.K.subtype (⇑π) F)
    (e : (1 : ℂ) ⊗ₜ[ℤ] (∑ i, b i) = geometricSum Z.setup Z.left Z.right Z.block.source g.compact)
    (hU : s = .C ∨ s = .M → ∀ i, b i ≤ predicted Z.normalizedProblem v i) :
    (∑ i with ordinary Z.normalizedProblem i, b i =
      ∑ i with ordinary Z.normalizedProblem i, predicted Z.normalizedProblem v i) ∧
      (s = .C ∨ s = .M → ∀ i, b i = predicted Z.normalizedProblem v i) := by
  have h := (Z.integral_geometric_iff a g _ c.left).mp e
  exact separate_terms Z.normalizedProblem v b
    (h.trans (predicted_sum Z.normalizedProblem (source_readings Z a).1).symm) hU

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
