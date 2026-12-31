import CombUnipotent.LeviExtension.ChartInputs

/-! # Passage to every normalized realization of the same character -/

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
  (r : SmoothPair A π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include r hb hμ

/-- Apply Theorem 7.5 once per change of realization. This yields the
transfer simultaneously for all the normalized section models. -/
theorem chart_transfer
    (w : (assignment (Z.diagrams.phase Z.factors.k).source
      (DualPart.momentDescent xs (q.1+q.2))).has π v)
    (c : ChartInputs Z D π σ) : ParabolicTransfer Z.normalizedProblem π σ :=
  Z.of_real_induction r hb hμ (chart_induction Z w c)

/-- Under the marked source hypothesis, neither the fibre nor the
source ranks have to be requested from parabolic induction. -/
theorem marked_transfer (a : markedSource Z.normalizedProblem π v)
    (c : ChartInputs Z D π σ) :
    v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q ∧
      sourceRanks Z.normalizedProblem π v ∧ ParabolicTransfer Z.normalizedProblem π σ := by
  have w := source_assignment Z.normalizedProblem r a
  obtain ⟨hv,hs⟩ := source_readings Z w
  exact ⟨hv,hs,chart_transfer Z r hb hμ w c⟩

end BMSZ.Theory.LeviExtension
