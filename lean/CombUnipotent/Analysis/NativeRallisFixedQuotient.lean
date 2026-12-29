import CombUnipotent.Analysis.NativeRallisSplitQuotient
import CombUnipotent.Analysis.NativeRallisFixedOutput

/-! # The actual topological quotient of smaller full lifts -/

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
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

variable (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include hπ hb hμ

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
theorem induced_residual (a : Contragredient Z.block.source π σ B)
    (hc : s = .Cstar)
    {ψ : Z.chart.frame.native.large →* ℂ} (hψ : Z.chart.frame.native.Natural ψ)
    {Y : Sections U} (hY : InducedCharts π σ Z.chart ψ Y)
    (cell : Z.family.IntegralData π B Z.middle Y)
    (T : Z.family.Iterates π B μ) :
    ThirdQuotient (piAct (Z.family.output T)) Y.τ
      (piAct fun j ↦ ⇑((Z.lower hc).lifts π j)) := by
  obtain ⟨f,p,hi,hf,hs,ho,hk,hp,_⟩ := Z.strict hc
  have hC := Rows.sum_images Z.family T hψ hY a.left (Z.output_cw a T)
  exact Z.family.star_sequence_of_splits T Z.split hπ hb hμ hc Z.index (Z.size Z.index)
    (Z.lower hc) cell hC (f := f) (p := p) hi.injective hf hs ho hk hp

end Fixed
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
