import CombUnipotent.Analysis.NativeRallisQuotientRows
import CombUnipotent.LeviExtension.DenseReading
import CombUnipotent.LeviExtension.UniformReading

/-! # The actual section sum before the numerical comparison -/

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

include c hb hμ

set_option maxHeartbeats 1200000 in
/-- All ordinary and switched summands are retained, also for a
source with repeated constituents. There is no induction formula
or upper bound for the multiplicities in the hypotheses. -/
theorem assigned_section_sum (a : sourceClass Z.normalizedProblem π v)
    (t : OnParabolic Z.normalizedProblem π σ Y)
    (T : Z.normalizedProblem.family.Iterates π B μ)
    (b : Cases s xs → MarkedCycle) (hx : ∀ i, secondClass Z.normalizedProblem T i (b i)) :
    ∃ y : Characters s → SYD.Cycle,
      (∀ j, Z.normalizedProblem.family.W.has (Y j).τ (y j)) ∧
      ∑ i, MYD.forget (b i) = ∑ j, y j := by
  let P := Z.normalizedProblem
  let u := (Z.diagrams.phase Z.factors.k).target
  obtain ⟨r⟩ := SourceNorms.smooth_pair c (Deck.genuine_of_class Z.block.source c.left a)
  let z := fun i ↦ MYD.forget (b i)
  have h (i) : P.family.W.has (P.family.output T i) (z i) := forget_output P T i _ (hx i)
  by_cases hc : s = .Cstar
  · have : Subsingleton (Characters s) := by
      rw [hc]
      exact inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨fun _ ↦ ∑ i, z i,Z.star_chart c hb hμ a hc t T z h,?_⟩
    symm
    exact Finset.sum_eq_single_of_mem (SiegelFactors.first s)
      (Finset.mem_univ _) (fun l _ hn ↦ (hn (Subsingleton.elim l _)).elim)
  choose y m using dense_readings_on_charts P r hb hμ hc u rfl t
    (fun j ↦ (t j).differential u) T z h
  exact ⟨y,m,section_sum P r hb hμ a t m (Z.diagrams.filtered xs) T z h⟩

/-- Existence and invariance under changing the good filtration
are consequences of the actual section comparison. -/
theorem assigned_section_readings (a : sourceClass Z.normalizedProblem π v)
    (t : OnParabolic Z.normalizedProblem π σ Y) :
    let u := (Z.diagrams.phase Z.factors.k).target
    let y := doubledOrbit s xs (q.1+q.2)
    ∃ b : Characters s → SYD.Cycle, ∀ j,
      Z.normalizedProblem.family.W.has (Y j).τ (b j) ∧
      ∀ F, Layers.Good (U.native.paths u.finite) U.native.K.subtype (Y j).τ F →
        (Moment.Cycle.orbitRanks U.space y).reads F.Gr (b j) := by
  let P := Z.normalizedProblem
  let u := (Z.diagrams.phase Z.factors.k).target
  obtain ⟨r⟩ := SourceNorms.smooth_pair c (Deck.genuine_of_class Z.block.source c.left a)
  obtain ⟨T⟩ := P.family.iterates_exist P.setup r.strong hb hμ
  obtain ⟨b,hb',_⟩ := Z.second_classes c a T
  obtain ⟨y,m,_⟩ := Z.assigned_section_sum c hb hμ a t T b hb'
  refine ⟨y,fun j ↦ ⟨m j,fun F hF ↦ ?_⟩⟩
  exact same_section_reading u _ (InducedCharts.genuine (Z.factors.natural j) (t j))
    (t j).weak_action.orbit (m j) hF

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
