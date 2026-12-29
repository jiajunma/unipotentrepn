import CombUnipotent.LeviExtension.SmallerSectionWeight
import CombUnipotent.LeviExtension.SectionBounds
import CombUnipotent.LeviExtension.SectionCriterion

/-! # The open weight on sections for every doubling row -/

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
variable {W : Type} [CommRing W]

set_option maxHeartbeats 1100000 in
include c hπ hb hμ in
/-- Across all the doubling rows, the open weight of the sections is
the weight of the measured second quotients. No lower estimate is used. -/
theorem section_fibre_weight
    (a : markedSource Z.normalizedProblem π v)
    (t : OnParabolic Z.normalizedProblem π σ Y)
    (F : ∀ j, Layers U.V (Y j).X)
    (g : ∀ j, Layers.Good (U.native.paths (Z.diagrams.phase Z.factors.k).target.finite)
      U.native.K.subtype (Y j).τ (F j))
    (T : Z.normalizedProblem.family.Iterates π B μ) (b : Cases s xs → SYD.Cycle)
    (hx : ∀ i, Z.normalizedProblem.family.W.has (Z.normalizedProblem.family.output T i) (b i))
    (w : SYD.Point → W) :
    let O := Moment.Cycle.orbitRanks U.space (doubledOrbit s xs (q.1+q.2))
    orbit_weight w (∑ i, b i) = ∑ j, fibre_weight O w (F j).Gr := by
  obtain ⟨r⟩ := SourceNorms.smooth_pair c hπ
  have a₀ := source_assignment Z.normalizedProblem r a
  by_cases hc : s = .Cstar
  · exact smaller_section_weight Z.normalizedProblem r hb hμ a₀ t hc
      ((RallisRange.decomposition Z.normalizedProblem).2 hc) rfl F g T b hx w
  obtain ⟨_,y,m⟩ := dense_section_bounds Z c hπ hb hμ a hc t F g
  have e : (∑ i, b i) = ∑ j, y j := section_sum Z.normalizedProblem r hb hμ a₀ t
    (y := y) (fun j ↦ (m j).1)
    (Z.diagrams.filtered xs) T b hx
  intro O
  rw [e,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ weight_of_reading O w (m j).2

end BMSZ.Theory.LeviExtension
