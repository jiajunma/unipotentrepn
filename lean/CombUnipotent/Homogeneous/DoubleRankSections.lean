import CombUnipotent.Homogeneous.DoubleRankRecover
import CombUnipotent.Analysis.NativeRallisQuotientSum

/-! # The normalized sum and the geometric side on a common system of rows -/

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

theorem signed_inclusion_injective :
    Function.Injective (fun x : SYD.Cycle ↦ (1 : ℂ) ⊗ₜ[ℤ] x) := by
  intro x y h
  exact BMSZ.Homogeneous.integral_test_injective .C
    (congrArg (fun u : ℂ ⊗[ℤ] SYD.Cycle ↦ doubleFactor .C • u) h)

/-- The number of prescribed characters supplies the factor in the
integral diagram lattice, prior to changing coefficients. -/
theorem sum_characters (z : SYD.Cycle) :
    ∑ _ : Characters s, z = doubleFactor s • z := by
  rw [Finset.sum_const,Finset.card_univ,← characters_card s,natCast_zsmul]

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
    [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
include c in
theorem geometric_rows (a : sourceClass Z.normalizedProblem π v)
    {F : Layers A.V E} (g : Layers.Good (A.native.paths Z.block.source.finite)
      A.native.K.subtype (⇑π) F) :
    geometricSum Z.setup Z.left Z.right Z.block.source g.compact =
      (1 : ℂ) ⊗ₜ[ℤ] (doubleFactor s • InducedWeak s xs q v) := by
  rw [TensorProduct.tmul_smul]
  exact geometricSum_assigned Z.block.source Z.setup Z.left Z.right c.left a g

include c hb hμ

set_option maxHeartbeats 1200000 in
/-- Weak readings may differ among the chosen normalized realizations.
Only equality of their sum is used for the full geometric comparison. -/
theorem geometric_section_sum (a : sourceClass Z.normalizedProblem π v)
    (t : OnParabolic Z.normalizedProblem π σ Y)
    (T : Z.normalizedProblem.family.Iterates π B μ)
    (b : Cases s xs → MarkedCycle) (hx : ∀ i, secondClass Z.normalizedProblem T i (b i))
    {F : Layers A.V E} (g : Layers.Good (A.native.paths Z.block.source.finite)
      A.native.K.subtype (⇑π) F) :
    ∃ y : Characters s → SYD.Cycle,
      (∀ j, Z.normalizedProblem.family.W.has (Y j).τ (y j)) ∧
      ∑ i, MYD.forget (b i) = ∑ j, y j ∧
      ((1 : ℂ) ⊗ₜ[ℤ] (∑ i, MYD.forget (b i)) =
          geometricSum Z.setup Z.left Z.right Z.block.source g.compact ↔
        ∑ j, y j = doubleFactor s • InducedWeak s xs q v) := by
  obtain ⟨y,hy,he⟩ := Z.assigned_section_sum c hb hμ a t T b hx
  refine ⟨y,hy,he,?_⟩
  rw [he,Z.geometric_rows c a g]
  exact signed_inclusion_injective.eq_iff

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
