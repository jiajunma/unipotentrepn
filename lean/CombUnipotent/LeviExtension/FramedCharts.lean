import CombUnipotent.LeviExtension.FramePair
import CombUnipotent.LeviExtension.RegularCharts

/-! # The orbit bound suffices on every normalized chart -/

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

/-- Choose one actual normalized realization per linear character.
The support condition specifies just the two shapes. The source and
target real coefficients are independent character data. -/
def FramedCharts :=
  ∀ j : Characters s, ∃ (Y : Sections U)
    (w : ClassicalSystem Z.factors.chart)
    (m : WavefrontRow.MatrixSupport Z.diagrams Z.factors.chart Y.τ)
    (x : real_source Z.factors.chart) (y : real_target Z.factors.chart),
    let p := frame_pair Z.diagrams Z.factors.chart a m x y
    InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
    (WavefrontRow.model Z.diagrams Z.factors.chart p).SchmidVilonen ∧
    RegularInputs r (Z.factors.natural j) (w.tests _) Y ∧
    Nonempty (chart_character r (Z.factors.natural j) (w.tests _) p).SingleLimits

omit [FirstCountableTopology E] [CompleteSpace E]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- Nonvanishing recovers the full support hypothesis of the
regular-character argument. -/
theorem regular_of_framed (t : FramedCharts Z r a) (hn : MYD.forget v ≠ 0) :
    RegularCharts Z r := by
  intro j
  obtain ⟨Y,w,m,x,y,c,sv,hs,l⟩ := t j
  have : SeparatingDual ℂ Y.X := Moment.separating
  exact ⟨Y,w,frame_pair Z.diagrams Z.factors.chart a m x y,c,sv,hs,l,
    frame_inclusion Z.diagrams Z.factors.chart a hn m⟩

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- For the weak comparison only the bound on all primes is needed.
This also covers the zero leading coefficient. -/
theorem framed_induction (t : FramedCharts Z r a) : Z.RealInduction π σ := by
  intro j
  obtain ⟨Y,w,m,x,y,c,sv,hs,⟨l⟩⟩ := t j
  have : SeparatingDual ℂ Y.X := Moment.separating
  let p := frame_pair Z.diagrams Z.factors.chart a m x y
  have eq := regular_top r (Z.factors.natural j) c w p hs Z.setup l
  exact ⟨Y,c,⟨WavefrontRow.of_split Z.diagrams Z.factors.chart p Z.setup a sv
    (frame_bound Z.diagrams Z.factors.chart a Z.setup m x y) eq⟩⟩

end BMSZ.Theory.LeviExtension
