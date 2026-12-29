import CombUnipotent.LeviExtension.FramedCharts
import CombUnipotent.LeviExtension.ChartSum
import CombUnipotent.LeviExtension.ChartMeasured

/-! # Weak cycles and normalized transfer from a two-shape support bound -/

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

include hb hμ

/-- Only the two-shape support bound is needed on one chart for
each character. No assumption on the leading coefficient occurs. -/
theorem framed_transfer (a : sourceClass Z.normalizedProblem π v) (t : FramedCharts Z r a) :
    ParabolicTransfer Z.normalizedProblem π σ :=
  Z.of_real_induction r hb hμ (framed_induction Z r a t)

/-- Both determinant choices contribute to the full sum. In the
switched cases the two weak inequalities separate them. -/
theorem framed_sums (a : sourceClass Z.normalizedProblem π v) (t : FramedCharts Z r a) :
    let P := Z.normalizedProblem
    TotalReading P π B μ v ∧
      ∀ (T : P.family.Iterates π B μ) (b : Cases s xs → MarkedCycle),
        (∀ i, secondClass P T i (b i)) →
        (s = .C ∨ s = .M → ∀ i, MYD.forget (b i) ≤ predicted P v i) →
        (∑ i with ordinary P i, MYD.forget (b i) =
          ∑ i with ordinary P i, predicted P v i) ∧
        (s = .C ∨ s = .M → ∀ i, MYD.forget (b i) = predicted P v i) := by
  obtain ⟨hv,hr⟩ := source_readings Z a
  have tot := Z.total_real r hb hμ hv hr (framed_induction Z r a t)
    (RallisRange.decomposition Z.normalizedProblem).2
  exact ⟨tot, fun T b hx ↦ separate_terms Z.normalizedProblem v _ (tot T b hx)⟩

/-- Marked sources supply the upper bounds. Existence, measured
equalities, doubling, and the actual weak class hold together. -/
theorem framed_measured (a : markedSource Z.normalizedProblem π v)
    (t : FramedCharts Z r (source_assignment Z.normalizedProblem r a)) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
        ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) ∧
          P.family.W.has (P.family.output T i) (predicted P v i) := by
  have w := source_assignment Z.normalizedProblem r a
  obtain ⟨e,o,it,d⟩ := Z.lemma_10_6_measured r hb hμ (source_readings Z w).1 a
    (framed_induction Z r w t)
  exact ⟨e,o,it,fun T i ↦ ⟨d T i,Z.normalizedProblem.family.forgets i
    ((o i).2 (T i)).2.second.integral⟩⟩

end BMSZ.Theory.LeviExtension
