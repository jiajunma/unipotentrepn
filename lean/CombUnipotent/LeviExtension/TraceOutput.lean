import CombUnipotent.LeviExtension.ChartAsymptotics
import CombUnipotent.LeviExtension.ChartMeasured

/-! # The actual marked outputs from the compact trace comparison -/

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
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {v : MarkedCycle}

variable {D : LocalData} [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn D)]
  [hAsymptotics : Fact (LocalData.AsymptoticsOn D)]
  [hNuclearTrace : Fact (LocalData.NuclearTraceOn D)]
  [hKernelExpansion : Fact (LocalData.KernelExpansionOn D)] {μ : ℝ}
  (r : SmoothPair A π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  (t : ChartTraces Z r D)
include t hb hμ

/-- The marked hypothesis ensures that the geometric upper estimates
hold. No preselected measurement of either integral is needed. -/
theorem trace_marked (a : markedSource Z.normalizedProblem π v) :
    let P := Z.normalizedProblem
    P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) ∧
        P.family.W.has (P.family.output T i) (predicted P v i) := by
  have w := source_assignment Z.normalizedProblem r a
  obtain ⟨_,o,it,d⟩ := Z.lemma_10_6_measured r hb hμ (source_readings Z w).1 a
    (trace_induction Z r w t)
  refine ⟨o,it,fun T i ↦ ⟨d T i,?_⟩⟩
  exact Z.normalizedProblem.family.forgets i ((o i).2 (T i)).2.second.integral

end BMSZ.Theory.LeviExtension
