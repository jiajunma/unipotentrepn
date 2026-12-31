import CombUnipotent.LeviExtension.ChartCharacter
import CombUnipotent.LeviExtension.ChartTransfer

/-! # Real cycles of the chart without an assumed induction equation -/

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
open _root_.ACResult WavefrontRow.Incidence.Germs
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

variable {D : LocalData} [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn D)]
  [hAsymptotics : Fact (LocalData.AsymptoticsOn D)]
  [hNuclearTrace : Fact (LocalData.NuclearTraceOn D)]
  [hKernelExpansion : Fact (LocalData.KernelExpansionOn D)]
  (r : SmoothPair A π σ B)

/-- Neither a comparison of characters nor a predicted cycle is part
of these registrations. The support inclusion concerns the entire
source variety. The kernel is taken in a fixed full vector picture. -/
def ChartTraces (D : LocalData) :=
  ∀ j : Characters s, ∃ (Y : Sections U)
    (a : InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y)
    (d : TraceTests Z.factors.chart)
    (p : WavefrontRow.Pair Z.diagrams Z.factors.chart π Y.τ),
    Weak.induction_inclusion Z.factors.chart (Z.diagrams.phase Z.factors.k).source
      (Z.diagrams.phase Z.index).target π Y.τ ∧
    WavefrontRow.model Z.diagrams Z.factors.chart p ∈ D.characterFamilies ∧
    TraceInputs r (Z.factors.natural j) a d D (vector_chart r (Z.factors.natural j) a).some ∧
    chart_character r (Z.factors.natural j) d p ∈ D.germs

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- Assemble the rank readings only after proving the matrix bound
and extracting the orbit equation from the trace calculation. -/
theorem trace_induction (w : sourceClass Z.normalizedProblem π v)
    (t : ChartTraces Z r D) : Z.RealInduction π σ := by
  intro j
  obtain ⟨Y,a,d,p,hi,sv,tr,g⟩ := t j
  have h := chart_top r (Z.factors.natural j) a d p _ Z.setup tr g
  refine ⟨Y,a,⟨WavefrontRow.of_split Z.diagrams Z.factors.chart p Z.setup w
    (hFamilySchmidVilonen.out _ sv) ?_ h⟩⟩
  exact fun _ _ ↦ section_bound Z.diagrams Z.factors.chart Z.setup w hi p.right

end BMSZ.Theory.LeviExtension
