import CombUnipotent.Analysis.NativeRallisBoundaryChart

/-! # Global support on the normalized sections of the quaternionic row -/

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

include c hb hμ

set_option maxHeartbeats 1000000 in
/-- For a source of arbitrary multiplicity, full lift bounds give
the required readings on the upper images. Each normalized section
then has a good filtration supported on the doubled orbit closure. -/
theorem star_of_bounds (a : sourceClass Z.normalizedProblem π v) (hc : s = .Cstar)
    (t : OnParabolic Z.normalizedProblem π σ Y)
    (geo : Z.normalizedProblem.family.UpperBounds π B μ v) :
    ∃ y : Characters s → SYD.Cycle, ∀ j, Z.normalizedProblem.family.W.has (Y j).τ (y j) := by
  let P := Z.normalizedProblem
  obtain ⟨r⟩ := SourceNorms.smooth_pair c (Deck.genuine_of_class Z.block.source c.left a)
  have hv := (source_readings Z a).1
  obtain ⟨_,b,m,_⟩ := P.family.measure_all P.setup hv r.strong hb hμ geo
  choose T _ g using m
  let y := fun i : Cases s xs ↦ MYD.forget (b i.val).integral
  have hx (i : Cases s xs) : P.family.W.has (P.family.output T i) (y i) :=
    forget_output P T i (b i.val).integral (g i).integral
  exact ⟨fun _ ↦ ∑ i, y i,Z.star_chart c hb hμ a hc t T y hx⟩

/-- On the marked locus no upper estimate or choice of a good
filtration is needed in the hypotheses. -/
theorem star_section_readings (a : markedSource Z.normalizedProblem π v) (hc : s = .Cstar)
    (t : OnParabolic Z.normalizedProblem π σ Y) :
    ∃ y : Characters s → SYD.Cycle, ∀ j, Z.normalizedProblem.family.W.has (Y j).τ (y j) := by
  obtain ⟨r⟩ := SourceNorms.smooth_pair c (Deck.genuine_of_orbit _ c.left a.2)
  exact Z.star_of_bounds c hb hμ (source_assignment Z.normalizedProblem r a) hc t
    (cycle_bounds Z.normalizedProblem Z.diagrams.readings a B μ)

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
