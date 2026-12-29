import CombUnipotent.Analysis.NativeRallisQuotientZero
import CombUnipotent.Analysis.NativeRallisQuotientSum

/-! # Vanishing predictions on the actual normalized sections -/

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
  {Y : Characters s → Sections U}

open Theory.LeviExtension

open Quotients

theorem actual_nonnegative {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {τ : U.G → X →L[ℂ] X}
    {z : SYD.Cycle} (h : Z.normalizedProblem.family.W.has τ z) : 0 ≤ z := by
  obtain ⟨ρ,x,_,hx,rfl⟩ := h
  have hn := Finsupp.mapDomain_mono (f := MYD.forgetPoint)
      ((assignment (Z.diagrams.phase Z.factors.k).target _).effective hx)
  rw [Finsupp.mapDomain_zero] at hn
  exact hn

include c hb hμ

set_option maxHeartbeats 1100000 in
/-- A vanishing induction cycle makes the lower estimate automatic
on actual sections, including the smaller oscillator case. -/
theorem vanishing_prediction (a : markedSource Z.normalizedProblem π v)
    (hz : InducedWeak s xs q v = 0) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
        ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) ∧
          P.family.W.has (P.family.output T i) (predicted P v i) := by
  let P := Z.normalizedProblem
  have hg := Deck.genuine_of_orbit Z.block.source c.left a.2
  obtain ⟨r⟩ := SourceNorms.smooth_pair c hg
  obtain ⟨Y,t,_⟩ := normalized_sections P r hb hμ
  obtain ⟨y,m⟩ := Z.assigned_section_readings c hb hμ (source_assignment P r a) t
  refine Z.marked_of_section_lower c hg hb hμ a y (fun j ↦ ⟨Y j,t j,(m j).1⟩)
    (fun _ ↦ (1 : ℤ)) (fun _ ↦ one_pos) ?_
  rw [hz,smul_zero]
  exact (weight_strict _ (fun _ ↦ one_pos)).monotone
    (Finset.sum_nonneg fun j _ ↦ Z.actual_nonnegative (m j).1)

/-- The weak hypothesis only concerns the chosen orbit. The source
may have nonempty support on smaller orbits. -/
theorem lemma_10_6_zero (a : sourceClass Z.normalizedProblem π v)
    (hz : MYD.forget v = 0) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
        ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) ∧
          P.family.W.has (P.family.output T i) (predicted P v i) := by
  have hp : InducedWeak s xs q v = 0 := by rw [InducedWeak,hz,map_zero]
  have he := Boundary.marked_zero a hz
  have ht := zero_orbit a hz
  rw [← he] at ht
  exact Z.vanishing_prediction c hb hμ ⟨a.2.1,ht⟩ hp

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
