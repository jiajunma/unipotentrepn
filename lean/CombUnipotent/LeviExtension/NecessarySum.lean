import CombUnipotent.LeviExtension.SectionSum
import CombUnipotent.LeviExtension.ChartInputs

/-! # Necessity of the complete section sum -/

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

variable {μ : ℝ}
  (r : SmoothPair A π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include r hb hμ in
/-- Once the second quotients have their predicted cycles, the total
on any normalized sections which admit a weak reading is forced. -/
theorem necessary_section_sum (a : sourceClass Z.normalizedProblem π v)
    (y : Characters s → SYD.Cycle)
    (t : ∀ j, ∃ Y : Sections U, InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
      Z.normalizedProblem.family.W.has Y.τ (y j))
    (out : Z.normalizedProblem.family.Outputs π B μ v) :
    (∑ j, y j) = doubleFactor s • InducedWeak s xs q v := by
  choose Y c m using t
  obtain ⟨T⟩ := (double_integrals Z.normalizedProblem r.strong hb hμ).1
  refine Eq.trans ?_ (predicted_sum Z.normalizedProblem (source_readings Z a).1)
  exact (section_sum Z.normalizedProblem r hb hμ a (Y := Y) (y := y) c m
    (Z.diagrams.filtered xs) T (predicted Z.normalizedProblem v) (fun i ↦
      Z.normalizedProblem.family.forgets i ((out i).2 (T i)).2.second.integral)).symm

end BMSZ.Theory.LeviExtension
