import CombUnipotent.LeviExtension.SectionMarked
import CombUnipotent.LeviExtension.NecessarySum

/-! # Equivalence of the scalar inequality with the actual output assertion -/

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

variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

include c hπ hb hμ in
/-- For the genuine marked row the scalar lower estimate is also
necessary. It is immaterial which weak readings of the sections are
used or which strictly positive weight is tested. -/
theorem _root_.BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows.section_lower_iff
    (a : markedSource Z.normalizedProblem π v)
    (y : Characters s → SYD.Cycle)
    (t : ∀ j, ∃ Y : Sections U, InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
      Z.normalizedProblem.family.W.has Y.τ (y j))
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p) :
    orbit_weight w (doubleFactor s • InducedWeak s xs q v) ≤ orbit_weight w (∑ j, y j) ↔
      Z.normalizedProblem.family.Outputs π B μ v := by
  constructor
  · exact fun e ↦ (Z.marked_of_section_lower c hπ hb hμ a y t w hw e).2.1
  intro out
  obtain ⟨r⟩ := SourceNorms.smooth_pair c hπ
  have eq := necessary_section_sum Z r hb hμ (source_assignment Z.normalizedProblem r a) y t out
  exact le_of_eq (congrArg (orbit_weight w) eq.symm)

end BMSZ.Theory.LeviExtension
