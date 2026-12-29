import CombUnipotent.Analysis.NativeRallisRealStrong
import CombUnipotent.Theory.WavefrontVectorNative

/-! # The actual normalized charts realize every smooth vector section -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional WavefrontRow

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {ψ : u.frame.native.large →* ℂ} {Y : Sections U}
  (r : SmoothPair A π σ B) (hψ : u.frame.native.Natural ψ)
  (a : InducedCharts π σ u ψ Y)

set_option maxHeartbeats 2400000 in
include r hψ a in
omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- The standardization of the open section data preserves the target.
Consequently all normalized vector sections occur on this very chart. -/
theorem vector_chart : Nonempty (VectorSection u ψ π Y) := by
  let c := SiegelCharacter.of_natural hψ
  cases a with
  | charts P _ hpr hσ _ =>
    obtain ⟨V,_,_,hV⟩ := P.standard c.bounds.1 hσ
    let L := TargetSections.mk V (NativeCoordinates.in_matrix u.first r.moderate)
    obtain ⟨d,hc⟩ := (c.controlled r Measure.haar).1
    have ht : c.diagonal.val = 1 := SiegelCharacter.natural_restriction hψ
    rw [ht] at hc
    refine vector_native u L hpr hc r.strong ?_
    exact InfinitesimalAction.weak
      (averaged V.source _ (fun g y z ↦ by rw [Induction.Model.rightF,V.right]) hV)

end BMSZ.Theory.LeviExtension
