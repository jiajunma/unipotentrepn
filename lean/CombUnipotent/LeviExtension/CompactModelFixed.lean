import CombUnipotent.LeviExtension.CompactModelRallis
import CombUnipotent.Analysis.NativeRallisFixedNative

/-! # Compact realization on the very sections of the two doubling identities -/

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
namespace Fixed

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Fixed s xs q A U R)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

open StarExact.Decay Theory.LeviExtension

set_option maxHeartbeats 2200000 in
/-- The integral data, direct sum in the first three cases, and
residual quotient in the fourth hold on one and the same family of
section spaces with the indicated compact modules. -/
theorem compact_7_12
    (a : Contragredient Z.block.source π σ B) (hπ : Genuine A.native.defining π)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ) :
    Nonempty (Z.family.Iterates π B μ) ∧
      (∀ (T : Z.family.Iterates π B μ) i, Z.family.Doubled i (T i)) ∧
      ∃ Y : Characters s → Sections U,
        (∀ j, InducedCharts π σ Z.chart (Z.factors.ψ j) (Y j)) ∧
        (∀ j, Z.family.IntegralData π B (Z.series j) (Y j)) ∧
        (∀ j, ∃ e : finiteSpace U.native.K.subtype (Y j).τ ≃ₗ[ℂ]
              rallisTensors Z.chart (Z.factors.ψ j) π,
          ∀ k x, e (compactPart U.native.K.subtype (Y j).τ k x) =
            rallisAction Z.chart (Z.factors.ψ j) π k (e x)) ∧
        (s ≠ .Cstar → ∀ T : Z.family.Iterates π B μ, Z.family.InducedSum T Y) ∧
        ∀ (hc : s = .Cstar) (T : Z.family.Iterates π B μ),
          ThirdQuotient (piAct (Z.family.output T)) (Y (SiegelFactors.first s)).τ
            (piAct fun j ↦ ⇑((Z.lower hc).lifts π j)) := by
  obtain ⟨a₀,a₁,Y,w,v,b⟩ := Z.theorem_7_12 a hπ hb hμ
  exact ⟨a₀,a₁,Y,w,v,fun j ↦ (w j).rallis_equiv (Z.factors.natural j) a.left,b⟩

end Fixed
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
