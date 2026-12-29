import CombUnipotent.LeviExtension.SectionFibreWeight

/-! # A single generic length test for all normalized doubling rows -/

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
variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

set_option maxHeartbeats 1100000 in
include c hπ hb hμ in
/-- A single weighted generic length inequality on the normalized
sections is equivalent to the complete marked output assertion. -/
theorem _root_.BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows.fibre_criterion
    (a : markedSource Z.normalizedProblem π v)
    (t : OnParabolic Z.normalizedProblem π σ Y)
    (F : ∀ j, Layers U.V (Y j).X)
    (g : ∀ j, Layers.Good (U.native.paths (Z.diagrams.phase Z.factors.k).target.finite)
      U.native.K.subtype (Y j).τ (F j))
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p) :
    let O := Moment.Cycle.orbitRanks U.space (doubledOrbit s xs (q.1+q.2))
    orbit_weight w (doubleFactor s • InducedWeak s xs q v) ≤
      ∑ j, fibre_weight O w (F j).Gr ↔ Z.normalizedProblem.family.Outputs π B μ v := by
  obtain ⟨r⟩ := SourceNorms.smooth_pair c hπ
  have hv := (source_readings Z (source_assignment Z.normalizedProblem r a)).1
  intro O
  constructor
  · intro e
    have geo := cycle_bounds Z.normalizedProblem Z.diagrams.readings a B μ
    refine (outputs_of_weighted Z.normalizedProblem r hb hμ hv w hw ?_ geo).2
    intro T b hx
    exact e.trans_eq (section_fibre_weight Z c hπ hb hμ a t F g T b hx w).symm
  intro out
  obtain ⟨T⟩ := (double_integrals Z.normalizedProblem r.strong hb hμ).1
  have e := section_fibre_weight Z c hπ hb hμ a t F g T (predicted Z.normalizedProblem v)
    (fun i ↦ Z.normalizedProblem.family.forgets i ((out i).2 (T i)).2.second.integral) w
  exact le_of_eq ((congrArg (orbit_weight w) (predicted_sum Z.normalizedProblem hv)).symm.trans e)

end BMSZ.Theory.LeviExtension
