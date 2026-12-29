import CombUnipotent.Analysis.NativeRallisRealTarget
import CombUnipotent.Analysis.IntegralCycleFamilyChartInduced
import CombUnipotent.Analysis.IntegralCycleFamilyChartElementary

/-! # Strong continuity on a natural parabolic chart from the open sections -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
open Analysis.QuotientDual Analysis.Symplectic Orbit Orbit.MYD
open Analysis.SectionTen.Moment
variable {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {μ : ℝ} (r : SmoothPair AG π σ B) (h : Setup s xs q)
  (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
variable {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections RG} {Y : Sections UG}

set_option maxHeartbeats 2400000 in
include r in
omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem InducedCharts.strong (hψ : u.frame.native.Natural ψ)
    (w : InducedCharts π σ u ψ Y) (y : Y.X) : Continuous fun g ↦ Y.τ g y := by
  let c := SiegelCharacter.of_natural hψ
  cases w with
  | charts P P' hpr hσ hπ =>
    obtain ⟨V,_,_,hV⟩ := P.standard c.bounds.1 hσ
    let R := TargetSections.mk V (NativeCoordinates.in_matrix u.first r.moderate)
    have wk := InfinitesimalAction.weak
      (averaged V.source _ (fun g y z ↦ by rw [Induction.Model.rightF,V.right]) hV)
    obtain ⟨d,hc⟩ := (c.controlled r Measure.haar).1
    have hc' : Diagonal.Forms.Controlled u.frame.native.Y
        (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) 1 (⇑π) d := by
      have ht : c.diagonal.val = 1 := SiegelCharacter.natural_restriction hψ
      rwa [ht] at hc
    have he := Chart.elementary u R hpr hc' r.strong wk
    exact Chart.induced u R hpr hc' he wk y

end BMSZ.Theory.GoodIntegral.Directional
