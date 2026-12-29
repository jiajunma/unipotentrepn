import CombUnipotent.LeviExtension.DensityFormula
import CombUnipotent.LeviExtension.FramedCharts

/-! # The exact single-group character inputs on both sets of charts -/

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
open _root_.ACResult WavefrontRow.Incidence.Germs WavefrontRow.Incidence.Germs.Column
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (Z : RallisRange.Rows s xs q A U R)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {v : MarkedCycle}

variable
  (r : SmoothPair A π σ B)
  (a : sourceClass Z.normalizedProblem π v)

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- The regular comparison uses exactly the two actual density
identities on the source and target actions. -/
theorem regular_density_iff :
    RegularCharts Z r ↔
    ∀ j : Characters s, ∃ (Y : Sections U)
      (w : ClassicalSystem Z.factors.chart)
      (p : WavefrontRow.Pair Z.diagrams Z.factors.chart π Y.τ),
      InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
      (WavefrontRow.model Z.diagrams Z.factors.chart p).SchmidVilonen ∧
      (CharacterDensity (canonicalMeasure Z.factors.chart (w.tests _)).dl (w.tests _).source
          (inducing Z.factors.chart π (Z.factors.ψ j) r.genuine (Z.factors.natural j)) ∧
        CharacterDensity U.dg (w.tests _).target (sectionAction Y)) ∧
      Nonempty (chart_character r (Z.factors.natural j) (w.tests _) p).SingleLimits ∧
      Weak.induction_inclusion Z.factors.chart (Z.diagrams.phase Z.factors.k).source
        (Z.diagrams.phase Z.index).target π Y.τ := by
  refine forall_congr' fun j ↦ exists_congr fun Y ↦ exists_congr fun w ↦ exists_congr fun p ↦ ?_
  refine and_congr_right fun c ↦ and_congr Iff.rfl ?_
  exact and_congr (regular_inputs_iff r (Z.factors.natural j) c w) Iff.rfl

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- The same two identities suffice for the comparison which uses
the two-shape matrix bound, including at zero source class. -/
theorem framed_density_iff :
    FramedCharts Z r a ↔
    ∀ j : Characters s, ∃ (Y : Sections U)
      (w : ClassicalSystem Z.factors.chart)
      (m : WavefrontRow.MatrixSupport Z.diagrams Z.factors.chart Y.τ)
      (x : real_source Z.factors.chart) (y : real_target Z.factors.chart),
      let p := frame_pair Z.diagrams Z.factors.chart a m x y
      InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
      (WavefrontRow.model Z.diagrams Z.factors.chart p).SchmidVilonen ∧
      (CharacterDensity (canonicalMeasure Z.factors.chart (w.tests _)).dl (w.tests _).source
          (inducing Z.factors.chart π (Z.factors.ψ j) r.genuine (Z.factors.natural j)) ∧
        CharacterDensity U.dg (w.tests _).target (sectionAction Y)) ∧
      Nonempty (chart_character r (Z.factors.natural j) (w.tests _) p).SingleLimits := by
  refine forall_congr' fun j ↦ exists_congr fun Y ↦ exists_congr fun w ↦
    exists_congr fun m ↦ exists_congr fun x ↦ exists_congr fun y ↦ ?_
  refine and_congr_right fun c ↦ and_congr Iff.rfl ?_
  exact and_congr (regular_inputs_iff r (Z.factors.natural j) c w) Iff.rfl

end BMSZ.Theory.LeviExtension
