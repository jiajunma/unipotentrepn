import CombUnipotent.LeviExtension.SectionBound
import CombUnipotent.Analysis.NativeRallisRealCharts

/-! # One normalized section model per Rallis character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open Cycle Cycle.Stabilizer BMSZ.Orbit.MYD BMSZ.Orbit.SYD _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open BMSZ.Cayley.KS

open GoodIntegral
open Analysis.StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors GoodIntegral.Directional
open ClassicalGroup.RallisRange
open _root_.ACResult
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (Z : RallisRange.Rows s xs q A U R)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {v : MarkedCycle}

/-- One realization for each of the characters of (7.21). The registrations
use its actual action and good filtrations, with the same flag as the
integral comparison. The support input has no orbit cutoff. -/
def ChartInputs (D : LocalData) (π : A.G →* (E →L[ℂ] E)) (σ : A.G →* (H →L[ℂ] H)) : Prop :=
  ∀ j : Characters s, ∃ Y : Sections U,
    InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
    Weak.induction_inclusion Z.factors.chart (Z.diagrams.phase Z.factors.k).source
      (Z.diagrams.phase Z.index).target π Y.τ ∧
    ∃ p : WavefrontRow.Pair Z.diagrams Z.factors.chart π Y.τ,
      WavefrontRow.model Z.diagrams Z.factors.chart p ∈ D.characterFamilies ∧
      WavefrontRow.model Z.diagrams Z.factors.chart p ∈ D.topFamilies

variable {D : LocalData} [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn D)]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn D)]
  (w : (assignment (Z.diagrams.phase Z.factors.k).source
    (DualPart.momentDescent xs (q.1+q.2))).has π v)

include w

omit hFamilySchmidVilonen hTopWavefront [PolynormableSpace ℂ E] in
theorem source_readings :
    v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q ∧
      sourceRanks Z.normalizedProblem π v :=
  ⟨source_member (k := Z.factors.k) Z.diagrams w, FamilyBounds.ranks _ w⟩

/-- The real cycles in the transfer arise from the two independent
comparisons after establishing the support bound on this chart. -/
theorem chart_induction (c : ChartInputs Z D π σ) : Z.RealInduction π σ := by
  intro j
  obtain ⟨Y,hY,hi,p,sv,hw⟩ := c j
  exact ⟨Y,hY,⟨section_cycles Z.diagrams Z.factors.chart Z.setup w hi p sv hw⟩⟩

end BMSZ.Theory.LeviExtension
