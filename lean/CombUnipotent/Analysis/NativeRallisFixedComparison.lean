import CombUnipotent.Analysis.NativeRallisFixedQuotient
import CombUnipotent.Analysis.NativeRallisFixedIntegrals
import CombUnipotent.Analysis.NativeRallisSplitInduction

/-! # Comparing the two integrations on a prescribed splitting -/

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

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1800000 in
theorem compare_sections
    {ψ : Characters s → Z.chart.frame.native.large →* ℂ}
    (hψ : ∀ j, Z.chart.frame.native.Natural (ψ j))
    (L : ∀ j, ScalarSection Z.chart (ψ j) (Z.series j))
    (a : Contragredient Z.block.source π σ B) (hπ : Genuine A.native.defining π)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ) :
    Nonempty (Z.family.Iterates π B μ) ∧
      (∀ (T : Z.family.Iterates π B μ) i, Z.family.Doubled i (T i)) ∧
      ∃ Y : Characters s → Sections U,
        (∀ j, InducedCharts π σ Z.chart (ψ j) (Y j)) ∧
        (∀ j, Z.family.IntegralData π B (Z.series j) (Y j)) ∧
        (s ≠ .Cstar → ∀ T : Z.family.Iterates π B μ, Z.family.InducedSum T Y) ∧
        ∀ (hc : s = .Cstar) (T : Z.family.Iterates π B μ),
          ThirdQuotient (piAct (Z.family.output T)) (Y (SiegelFactors.first s)).τ
            (piAct fun j ↦ ⇑((Z.lower hc).lifts π j)) := by
  obtain ⟨r⟩ := SourceNorms.smooth_pair a hπ
  obtain ⟨e,h⟩ := Z.double_integrals r.strong hb hμ
  choose Y t p using fun j ↦ Directional.theorem_7_5_of_split r (Z.split Z.index)
    hb hμ (hψ j) (L j)
  exact ⟨e,h,Y,t,p,fun hn ↦ Z.induced_direct r.strong hb hμ hn p,
    fun hc ↦ Z.induced_residual r.strong hb hμ a hc (hψ _) (t _) (p _)⟩

end Fixed
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
