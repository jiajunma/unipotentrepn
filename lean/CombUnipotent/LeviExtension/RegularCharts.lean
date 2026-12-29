import CombUnipotent.LeviExtension.RegularFormula
import CombUnipotent.LeviExtension.ChartAsymptotics

/-! # The real induction data from finite rank character tests -/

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

/-- The four requirements on a single realization are the comparison
of graded and real multiplicities, the regular characters of the two
actions, the ordinary single-group limits, and the support inclusion. -/
def RegularCharts :=
  ∀ j : Characters s, ∃ (Y : Sections U)
    (w : ClassicalSystem Z.factors.chart)
    (p : WavefrontRow.Pair Z.diagrams Z.factors.chart π Y.τ),
    InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
    (WavefrontRow.model Z.diagrams Z.factors.chart p).SchmidVilonen ∧
    RegularInputs r (Z.factors.natural j) (w.tests _) Y ∧
    Nonempty (chart_character r (Z.factors.natural j) (w.tests _) p).SingleLimits ∧
    Weak.induction_inclusion Z.factors.chart (Z.diagrams.phase Z.factors.k).source
      (Z.diagrams.phase Z.index).target π Y.τ

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- The transfer hypothesis on real cycles now follows from the
individual character comparisons and the matrix support estimate. -/
theorem regular_induction (a : sourceClass Z.normalizedProblem π v)
    (t : RegularCharts Z r) : Z.RealInduction π σ := by
  intro j
  obtain ⟨Y,w,p,y,sv,hs,⟨l⟩,hi⟩ := t j
  have eq := regular_top r (Z.factors.natural j) y w p hs Z.setup l
  exact ⟨Y,y,⟨WavefrontRow.of_split Z.diagrams Z.factors.chart p Z.setup a sv
    (fun _ _ ↦ section_bound Z.diagrams Z.factors.chart Z.setup a hi p.right) eq⟩⟩

end BMSZ.Theory.LeviExtension
