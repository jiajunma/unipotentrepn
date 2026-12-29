import CombUnipotent.LeviExtension.CompactModelRallis
import CombUnipotent.Analysis.NativeRallisDoublingNative
import CombUnipotent.Analysis.NativeRallisDeckCycles

/-! # The section spaces on the input and output sides of 10.6 -/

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

open StarExact.Decay Theory.LeviExtension

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
set_option maxHeartbeats 1500000 in
/-- Every actual section model in the comparison has this compact
module. There is no cycle assumption on the target. -/
theorem compact_chart (a : CasselmanWallach Z.block.source π) (j : Characters s)
    {Y : Sections U} (w : InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y) :
    ∃ e : finiteSpace U.native.K.subtype Y.τ ≃ₗ[ℂ]
        rallisTensors Z.factors.chart (Z.factors.ψ j) π,
      ∀ k x, e (compactPart U.native.K.subtype Y.τ k x) =
        rallisAction Z.factors.chart (Z.factors.ψ j) π k (e x) :=
  w.rallis_equiv (Z.factors.natural j) a

include c hb hμ in
set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 1800000 in
/-- On the actual rows of 10.6 an assigned source already determines
the central sign. Retain both the integral models and their compact
intertwiners throughout the conclusions of 7.12. -/
theorem compact_doubling (a : sourceClass Z.normalizedProblem π v) :
    let P := Z.normalizedProblem
    Nonempty (P.family.Iterates π B μ) ∧
      (∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i)) ∧
      ∃ Y, OnParabolic P π σ Y ∧
        (∀ j, P.family.IntegralData π B (P.factors.series j) (Y j)) ∧
        (∀ j, ∃ e : finiteSpace U.native.K.subtype (Y j).τ ≃ₗ[ℂ]
              rallisTensors Z.factors.chart (Z.factors.ψ j) π,
          ∀ k x, e (compactPart U.native.K.subtype (Y j).τ k x) =
            rallisAction Z.factors.chart (Z.factors.ψ j) π k (e x)) ∧
        (P.s ≠ .Cstar → ∀ T : P.family.Iterates π B μ, P.family.InducedSum T Y) ∧
        ∀ hc : P.s = .Cstar,
          ResidualQuotient P π B μ (LowerFamily.Z P hc) (Y (SiegelFactors.first P.s)) := by
  have hπ := Deck.genuine_of_class Z.block.source c.left a
  obtain ⟨a₀,a₁,Y,w,z,b⟩ := Z.theorem_7_12_contragredient c hπ hb hμ
  exact ⟨a₀,a₁,Y,w,z,fun j ↦ Z.compact_chart c.left j (w j),b⟩

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
