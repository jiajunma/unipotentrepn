import CombUnipotent.Homogeneous.DoubleRankSections
import CombUnipotent.Analysis.NativeRallisQuotientMixed

/-! # Comparison of the actual second quotients with the doubled geometric sum -/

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

include c hb hμ

set_option maxHeartbeats 1200000 in
/-- The sum comparison for arbitrary multiplicities. The induction
input concerns only the chosen full section models. -/
theorem lemma_10_6_geometric (a : sourceClass Z.normalizedProblem π v)
    (t : OnParabolic Z.normalizedProblem π σ Y)
    (T : Z.normalizedProblem.family.Iterates π B μ)
    (b : Cases s xs → MarkedCycle) (hx : ∀ i, secondClass Z.normalizedProblem T i (b i))
    (h938 : ∀ j, Z.normalizedProblem.family.W.has (Y j).τ (InducedWeak s xs q v)) :
    ∑ i, MYD.forget (b i) = doubleFactor s • InducedWeak s xs q v ∧
    ∀ {F : Layers A.V E} (g : Layers.Good (A.native.paths Z.block.source.finite)
      A.native.K.subtype (⇑π) F),
      (1 : ℂ) ⊗ₜ[ℤ] (∑ i, MYD.forget (b i)) =
        geometricSum Z.setup Z.left Z.right Z.block.source g.compact := by
  obtain ⟨y,hy,he⟩ := Z.assigned_section_sum c hb hμ a t T b hx
  have hh : y = fun _ ↦ InducedWeak s xs q v := funext fun j ↦
    Z.normalizedProblem.family.W.equiv (hy j) (h938 j)
      (ContinuousLinearEquiv.refl ℂ (Y j).X) (fun _ _ ↦ rfl)
  rw [he,hh,sum_characters]
  exact ⟨rfl,fun g ↦ (Z.geometric_rows c a g).symm⟩

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
