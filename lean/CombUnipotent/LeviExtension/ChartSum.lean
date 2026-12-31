import CombUnipotent.LeviExtension.ChartTransfer
import CombUnipotent.Analysis.NativeRallisCyclesNative

/-! # Weak sums for arbitrary source ranks on the prescribed blocks -/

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

/-- No multiplicity-free hypothesis is needed for the sum over *both*
determinant choices. Restriction to the untwisted sum is a later step. -/
theorem chart_total (a : sourceClass Z.normalizedProblem π v) :
    TotalReading Z.normalizedProblem π B μ v := by
  obtain ⟨r⟩ := SourceNorms.smooth_pair c hπ
  obtain ⟨hv,hr⟩ := source_readings Z a
  exact Z.total_real r hb hμ hv hr (chart_induction Z a t)
    (RallisRange.decomposition Z.normalizedProblem).2

/-- For the two switched types the only remaining geometric input to
separate the terms is a weak inequality for the second integrals. -/
theorem chart_weak (a : sourceClass Z.normalizedProblem π v)
    (T : Z.normalizedProblem.family.Iterates π B μ)
    (b : Cases s xs → MarkedCycle) (hx : ∀ i, secondClass Z.normalizedProblem T i (b i))
    (hg : s = .C ∨ s = .M → ∀ i, MYD.forget (b i) ≤ predicted Z.normalizedProblem v i) :
    let P := Z.normalizedProblem
    (∑ i with ordinary P i, MYD.forget (b i) =
        ∑ i with ordinary P i, predicted P v i) ∧
      (s = .C ∨ s = .M → ∀ i, MYD.forget (b i) = predicted P v i) :=
  separate_terms Z.normalizedProblem v (fun i ↦ MYD.forget (b i))
    (chart_total Z c hπ hb hμ t a T b hx) hg

end BMSZ.Theory.LeviExtension
