import CombUnipotent.Analysis.NativeRallisRealWave

/-!
# The wavefront calculation on one chart per Rallis character

The two real cycles refer to the actions on the input and a single
chosen induction. The other realizations are compared at the level
of the integrals of Theorem 7.5.
-/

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

def RealInduction (π : A.G →* (E →L[ℂ] E)) (σ : A.G →* (H →L[ℂ] H)) : Prop :=
  ∀ j : Characters s, ∃ Y : Sections U,
    InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
    Nonempty (Weak.RealCycles Z.diagrams Z.factors.chart π Y.τ)

variable
  {μ : ℝ} (r : SmoothPair A π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

include r hb hμ in
theorem of_real_induction (w : Z.RealInduction π σ) :
    ParabolicTransfer Z.normalizedProblem π σ := by
  intro j Y' hY'
  obtain ⟨Y,hY,⟨u⟩⟩ := w j
  have hψ := Z.factors.natural j
  have S := Z.factors.normalized j
  obtain ⟨a⟩ := transfer_from_chart Z.diagrams Z.factors.chart r hψ hY u
  obtain ⟨e,he⟩ := integral_data_equiv (hY.integral r Z.setup hb hμ hψ S)
    (InducedCharts.integral r Z.setup hb hμ hψ S hY')
  exact transfer_along Z.diagrams Z.factors.chart a e he

include hv in
theorem to_real_induction (a : sourceRanks Z.normalizedProblem π v)
    (w : ParabolicTransfer Z.normalizedProblem π σ) : Z.RealInduction π σ := by
  intro j
  obtain ⟨Y,hY⟩ := Directional.target_exists π σ (Z.factors.natural j)
  obtain ⟨t⟩ := w j Y hY
  exact ⟨Y,hY,wave_of_transfer Z.diagrams Z.factors.chart hv a t⟩

include hv r hb hμ in
theorem transfer_iff_real_induction (a : sourceRanks Z.normalizedProblem π v) :
    ParabolicTransfer Z.normalizedProblem π σ ↔ Z.RealInduction π σ :=
  ⟨Z.to_real_induction hv a,Z.of_real_induction r hb hμ⟩

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
