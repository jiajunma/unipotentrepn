import CombUnipotent.LeviExtension.SectionLower
import CombUnipotent.Analysis.NativeRallisRealCharts
import CombUnipotent.Analysis.NativeRallisMeasured

/-!
# Reading the two integral lifts from ranks on induced sections

The input concerns just the sections of the normalized parabolic
induction. The strict sequence in the quaternionic case is the
one proved on the given rows of the family.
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
open Moment.Cycle.Stabilizer.FamilyBounds Theory.LeviExtension
namespace RallisRange

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer

section

variable (P : SiegelProblem)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)}
  {B : Pairing E H} {v : MarkedCycle}
  (r : SmoothPair P.A π σ B)
  (hb : Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B)
  (hμ : -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ)
  (hv : v ∈ fibreSpan P.s.dual (DualPart.momentDescent P.xs (P.q.1+P.q.2)) P.q)

/-- The direct formula for the signed weak cycle on normalized parabolic charts. -/
def ChartRanks (π : P.A.G →* (E →L[ℂ] E)) (σ : P.A.G →* (H →L[ℂ] H))
    (v : MarkedCycle) : Prop :=
  ∀ (j : Characters P.s) (Y : Sections P.U),
    InducedCharts π σ P.factors.chart (P.factors.ψ j) Y →
      P.family.W.has Y.τ (InducedWeak P.s P.xs P.q v)

include r hv in
omit [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem ranks_of_transfer (a : markedSource P π v) (w : ParabolicTransfer P π σ) :
    ChartRanks P π σ v :=
  fun j Y hY ↦ induced_cycle P r hv a (Classical.choice (w j Y hY))

/-- Independent readings on a single normalized chart per character and
one positive integer weight on the signed orbits of the doubled target. -/
def SectionEstimate (π : P.A.G →* (E →L[ℂ] E)) (σ : P.A.G →* (H →L[ℂ] H))
    (v : MarkedCycle) : Prop :=
  ∃ y : Characters P.s → SYD.Cycle,
    (∀ j, ∃ Y : Sections P.U, InducedCharts π σ P.factors.chart (P.factors.ψ j) Y ∧
      P.family.W.has Y.τ (y j)) ∧
    ∃ w : SYD.Point → ℤ, (∀ i, 0 < w i) ∧
      orbit_weight w (doubleFactor P.s • InducedWeak P.s P.xs P.q v) ≤
        orbit_weight w (∑ j, y j)

theorem estimate_of_ranks (w : ChartRanks P π σ v) : SectionEstimate P π σ v := by
  refine ⟨fun _ ↦ InducedWeak P.s P.xs P.q v,?_,fun _ ↦ 1,fun _ ↦ one_pos,?_⟩
  · intro j
    obtain ⟨Y,h⟩ := Directional.target_exists π σ (P.factors.natural j)
    exact ⟨Y,h,w j Y h⟩
  rw [Finset.sum_const,Finset.card_univ,← characters_card P.s,natCast_zsmul]

end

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

variable
  {μ : ℝ} (r : SmoothPair A π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
include r hb hμ hv in
theorem ranks_of_real (a : markedSource Z.normalizedProblem π v) (w : Z.RealInduction π σ) :
    ChartRanks Z.normalizedProblem π σ v :=
  ranks_of_transfer Z.normalizedProblem r hv a (Z.of_real_induction r hb hμ w)

include r hb hμ

theorem measurements_of_estimate (a : markedSource Z.normalizedProblem π v)
    (w : SectionEstimate Z.normalizedProblem π σ v) :
    ∃ x y, Z.normalizedProblem.family.Measurements π B μ v x y ∧
      SectionTen.Equalities s xs q v x y := by
  let P := Z.normalizedProblem
  obtain ⟨y,t,f,hf,e⟩ := w
  exact (Z.outputs_of_section_lower r hb hμ (source_assignment P r a) y t f hf e
    (cycle_bounds P Z.diagrams.readings a B μ)).1

theorem entry_of_estimate (a : markedSource Z.normalizedProblem π v)
    (w : SectionEstimate Z.normalizedProblem π σ v) (k : Cases s xs) :
    let c := formula s xs q k.val.1 (SectionTen.source v k.val.2)
    (Z.normalizedProblem.family.entry k).Realized π B ⟨c,c,c⟩ := by
  intro c
  obtain ⟨x,y,hx,hy⟩ := Z.measurements_of_estimate r hb hμ a w
  have he : x k.val = ⟨c,c,c⟩ := by
    have ha : (x k.val).agree c := (hy k.val k.property).1
    generalize x k.val = u at ha ⊢
    obtain ⟨i,f,t⟩ := u
    change i = c ∧ f = c ∧ t = c at ha
    rw [ha.1,ha.2.1,ha.2.2]
  rw [← he]
  exact hx.first k

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
