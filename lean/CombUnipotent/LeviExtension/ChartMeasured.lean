import CombUnipotent.LeviExtension.ChartTransfer
import CombUnipotent.Analysis.NativeRallisCyclesNative

/-! # Measured comparison on the genuine marked source -/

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
  [hTopWavefront : Fact (LocalData.TopWavefrontOn D)] {μ : ℝ}
  (c : Contragredient Z.block.source π σ B) (hπ : InductionStep.Genuine A.native.defining π)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  (t : ChartInputs Z D π σ)
include c hπ hb hμ t

/-- In the marked subcategory the geometric inequalities follow from the
source. Every second integral, including each determinant choice, is read
on its own quotient. -/
theorem chart_marked_weak (a : markedSource Z.normalizedProblem π v)
    (T : Z.normalizedProblem.family.Iterates π B μ)
    (b : Cases s xs → MarkedCycle) (hx : ∀ i, secondClass Z.normalizedProblem T i (b i)) :
    let P := Z.normalizedProblem
    (∑ i with ordinary P i, MYD.forget (b i) =
        ∑ i with ordinary P i, predicted P v i) ∧
      (s = .C ∨ s = .M → ∀ i, MYD.forget (b i) = predicted P v i) := by
  obtain ⟨r⟩ := SourceNorms.smooth_pair c hπ
  have w := source_assignment Z.normalizedProblem r a
  obtain ⟨hv,hr⟩ := source_readings Z w
  exact Z.lemma_10_6_weak r hb hμ hv hr (chart_induction Z w t) T b hx
    (fun _ ↦ cycle_bounds Z.normalizedProblem Z.diagrams.readings a B μ)

/-- The measured output, including existence of the iterated integrals
and the doubling property on all their realizations. -/
theorem chart_measured (a : markedSource Z.normalizedProblem π v) :
    let P := Z.normalizedProblem
    (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
      P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) := by
  obtain ⟨r⟩ := SourceNorms.smooth_pair c hπ
  have w := source_assignment Z.normalizedProblem r a
  exact Z.lemma_10_6_measured r hb hμ (source_readings Z w).1 a (chart_induction Z w t)

end BMSZ.Theory.LeviExtension
