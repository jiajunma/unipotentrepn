import CombUnipotent.LeviExtension.MeasureSections
import CombUnipotent.LeviExtension.SectionMarked

/-! # Removing the existence hypothesis on dense normalized rows -/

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
  (c : Contragredient Z.block.source π σ B) (hπ : InductionStep.Genuine A.native.defining π)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

variable {Y : Characters s → Sections U}

include c hπ hb hμ in
/-- A marked source at the ordinary convergence bound gives a weak
reading on every differentiable normalized section. The same cycle
is obtained from every good filtration of the summand. -/
theorem dense_section_readings
    (a : markedSource Z.normalizedProblem π v) (hn : s ≠ .Cstar)
    (t : OnParabolic Z.normalizedProblem π σ Y)
    (db : ∀ j, Nonempty (Differential (U.native.paths (Z.diagrams.phase Z.factors.k).target.finite)
      (Y j).τ)) :
    ∃ y : Characters s → SYD.Cycle, ∀ j,
      Z.normalizedProblem.family.W.has (Y j).τ (y j) ∧
      ∀ F, Layers.Good (U.native.paths (Z.diagrams.phase Z.factors.k).target.finite)
        U.native.K.subtype (Y j).τ F →
        (Moment.Cycle.orbitRanks U.space (doubledOrbit s xs (q.1+q.2))).reads F.Gr (y j) := by
  obtain ⟨r⟩ := SourceNorms.smooth_pair c hπ
  have hv := (source_readings Z (source_assignment Z.normalizedProblem r a)).1
  let D := (Z.diagrams.phase Z.factors.k).target
  have geo := cycle_bounds Z.normalizedProblem Z.diagrams.readings a B μ
  choose y m using measured_section_readings Z.normalizedProblem r hb hμ hv hn D rfl t db geo
  refine ⟨y,fun j ↦ ⟨m j,fun F hF ↦ ?_⟩⟩
  exact same_section_reading D _ (InducedCharts.genuine (Z.factors.natural j) (t j))
    (InducedCharts.strong r (Z.factors.natural j) (t j)) (m j) hF

end BMSZ.Theory.LeviExtension
