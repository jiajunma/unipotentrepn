import CombUnipotent.LeviExtension.OutputSections
import CombUnipotent.LeviExtension.ChartInputs

/-! # The numerical lower bound in the normalized Rallis family -/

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

variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

include r hb hμ in
/-- A single scalar inequality for the normalized induction sections
is enough. The character classes are allowed to be different. -/
theorem _root_.BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows.outputs_of_section_lower
    (a : sourceClass Z.normalizedProblem π v)
    (y : Characters s → SYD.Cycle)
    (t : ∀ j, ∃ Y : Sections U, InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
      Z.normalizedProblem.family.W.has Y.τ (y j))
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (e : orbit_weight w (doubleFactor s • InducedWeak s xs q v) ≤ orbit_weight w (∑ j, y j))
    (geo : Z.normalizedProblem.family.UpperBounds π B μ v) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
        ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) ∧
          P.family.W.has (P.family.output T i) (predicted P v i) := by
  choose Y c m using t
  obtain ⟨e',o⟩ := outputs_from_sections Z.normalizedProblem r hb hμ (source_readings Z a).1
    a (Y := Y) (y := y) c m (Z.diagrams.filtered xs) w hw e geo
  obtain ⟨it,d⟩ := double_integrals Z.normalizedProblem r.strong hb hμ
  exact ⟨e',o,it,fun T i ↦ ⟨d T i,Z.normalizedProblem.family.forgets i
    ((o i).2 (T i)).2.second.integral⟩⟩

end BMSZ.Theory.LeviExtension
