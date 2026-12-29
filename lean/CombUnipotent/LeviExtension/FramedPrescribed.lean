import CombUnipotent.LeviExtension.FramedTransfer

/-! # The prescribed genuine pair and independence of completion -/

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

omit [FirstCountableTopology E] [CompleteSpace E]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- The two normalized representations depend on the genuine source
action, independently of the Hilbert completion used in the pairing. -/
theorem framed_independent (a : sourceClass Z.normalizedProblem π v)
    (r r' : SmoothPair A π σ B) : FramedCharts Z r a ↔ FramedCharts Z r' a := by
  rfl

include hb hμ in
/-- The genuine contragredient pair of the paper suffices. At a marked
source this includes the actual weak reading for each second quotient.
No choice of Hilbert norm or source filtration is a separate input. -/
theorem framed_prescribed (a : sourceClass Z.normalizedProblem π v)
    (t : FramedCharts Z (SourceNorms.smooth_pair c hπ).some a) :
    let P := Z.normalizedProblem
    TotalReading P π B μ v ∧
    (markedSource P π v →
      (∃ a b, P.family.Measurements π B μ v a b ∧ SectionTen.Equalities s xs q v a b) ∧
        P.family.Outputs π B μ v ∧ Nonempty (P.family.Iterates π B μ) ∧
          ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) ∧
            P.family.W.has (P.family.output T i) (predicted P v i)) := by
  let r := (SourceNorms.smooth_pair c hπ).some
  exact ⟨(framed_sums Z r hb hμ a t).1,fun g ↦ framed_measured Z r hb hμ g t⟩

end BMSZ.Theory.LeviExtension
