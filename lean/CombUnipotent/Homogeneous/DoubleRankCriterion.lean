import CombUnipotent.Homogeneous.DoubleRankSectionSum
import CombUnipotent.Homogeneous.DoubleRankRecover
import CombUnipotent.LeviExtension.SectionCriterion

/-! # Detecting equality with the geometric sum on the actual marked locus -/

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

open BMSZ.Homogeneous (integral_test_injective)

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E] in
theorem integral_geometric_iff (a : sourceClass Z.normalizedProblem π v)
    {F : Layers A.V E} (g : Layers.Good (A.native.paths Z.block.source.finite)
      A.native.K.subtype (⇑π) F) (x : SYD.Cycle)
    (d : CasselmanWallach Z.block.source π) :
    (1 : ℂ) ⊗ₜ[ℤ] x = geometricSum Z.setup Z.left Z.right Z.block.source g.compact ↔
      x = doubleFactor s • InducedWeak s xs q v := by
  rw [geometricSum_assigned Z.block.source Z.setup Z.left Z.right d a g,
    ← TensorProduct.tmul_smul]
  exact ⟨fun h ↦ integral_test_injective s (congrArg (doubleFactor s • ·) h),
    fun h ↦ by rw [h]⟩

include c hb hμ in
set_option maxHeartbeats 1200000 in
theorem geometric_iff_outputs
    (a : markedSource Z.normalizedProblem π v)
    (hπ : InductionStep.Genuine A.native.defining π)
    (y : Characters s → SYD.Cycle)
    (t : ∀ j, ∃ Y : Sections U, InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
      Z.normalizedProblem.family.W.has Y.τ (y j))
    {F : Layers A.V E} (g : Layers.Good (A.native.paths Z.block.source.finite)
      A.native.K.subtype (⇑π) F) :
    (1 : ℂ) ⊗ₜ[ℤ] (∑ j, y j) = geometricSum Z.setup Z.left Z.right Z.block.source g.compact ↔
      Z.normalizedProblem.family.Outputs π B μ v := by
  obtain ⟨r⟩ := SourceNorms.smooth_pair c hπ
  have hv := source_assignment Z.normalizedProblem r a
  rw [Z.integral_geometric_iff hv g _ c.left]
  constructor
  · intro e
    apply (Z.section_lower_iff c hπ hb hμ a y t (fun _ ↦ (1 : ℤ)) (fun _ ↦ one_pos)).mp
    rw [e]
  · exact necessary_section_sum Z r hb hμ hv y t

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
