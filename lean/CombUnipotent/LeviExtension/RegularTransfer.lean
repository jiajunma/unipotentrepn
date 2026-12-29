import CombUnipotent.LeviExtension.RegularCharts
import CombUnipotent.LeviExtension.ChartSum

/-! # Lemma 10.6 via the regular characters of the two actual actions -/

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
  (t : RegularCharts Z r)
include t hb hμ

/-- The ordinary convergence range upgrades these individual character
calculations to transfer for every normalized realization. -/
theorem regular_transfer (a : sourceClass Z.normalizedProblem π v) :
    ParabolicTransfer Z.normalizedProblem π σ :=
  Z.of_real_induction r hb hμ (regular_induction Z r a t)

/-- For an arbitrary source the sum over the determinant choices is
unconditional on their separation. Two weak inequalities suffice to
remove the auxiliary choice in the switched types. -/
theorem regular_sums (a : sourceClass Z.normalizedProblem π v) :
    let P := Z.normalizedProblem
    TotalReading P π B μ v ∧
      ∀ (T : P.family.Iterates π B μ) (b : Cases s xs → MarkedCycle),
        (∀ i, secondClass P T i (b i)) →
        (s = .C ∨ s = .M → ∀ i, MYD.forget (b i) ≤ predicted P v i) →
        (∑ i with ordinary P i, MYD.forget (b i) =
          ∑ i with ordinary P i, predicted P v i) ∧
        (s = .C ∨ s = .M → ∀ i, MYD.forget (b i) = predicted P v i) := by
  obtain ⟨hv,hr⟩ := source_readings Z a
  have tot := total_of_ranks Z.normalizedProblem r hb hμ hv hr
    (regular_transfer Z r hb hμ t a) (RallisRange.decomposition Z.normalizedProblem).2
    (Z.diagrams.filtered xs)
  exact ⟨tot,fun T b hx ↦ separate_terms Z.normalizedProblem v _ (tot T b hx)⟩

/-- On a marked source every second integral has its actual predicted
weak class, independently of the choice of quotient. -/
theorem regular_outputs (a : markedSource Z.normalizedProblem π v) :
    let P := Z.normalizedProblem
    P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) ∧
        P.family.W.has (P.family.output T i) (predicted P v i) := by
  have h := source_assignment Z.normalizedProblem r a
  have geo := cycle_bounds Z.normalizedProblem Z.diagrams.readings a B μ
  obtain ⟨_,o⟩ := outputs_of_total Z.normalizedProblem r hb hμ (source_readings Z h).1
    (regular_sums Z r hb hμ t h).1 geo
  obtain ⟨it,d⟩ := double_integrals Z.normalizedProblem r.strong hb hμ
  exact ⟨o,it,fun T i ↦ ⟨d T i,Z.normalizedProblem.family.forgets i
    ((o i).2 (T i)).2.second.integral⟩⟩

end BMSZ.Theory.LeviExtension
