import CombUnipotent.Theory.WavefrontVectorNative
import CombUnipotent.Theory.WavefrontVectorEquiv

/-! # The analytic data determine the small induced representation -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

  rowUniform conjugateUniform rowGroup

open Orbit Orbit.MYD

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i k : Cases s xs} {Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i} {X : Smooth A}
  {u : Z.family.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections RG} {Y : Sections UG}

set_option maxHeartbeats 2200000 in
theorem Analytic.vector (hsetup : Setup s xs q)
    (ht : A.cycle ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (r : Result X) (hg : GoodGrowth.Moderate X)
    (hψ : u.frame.native.Natural ψ) (z : Analytic Z X u ψ L Y) :
    Nonempty (VectorSection u ψ X.π Y) := by
  have : CompleteSpace X.E := r.complete
  have : IsUniformAddGroup (Bar X.E) := isUniformAddGroup_of_addCommGroup
  obtain ⟨hψ,hpow,hdeck⟩ := hψ
  cases z with
  | chart V₁ V₂ hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hT₁ hT₂ hσ hπ _ =>
    let R := TargetSections.mk V₁ (NativeCoordinates.in_matrix u.first hg)
    obtain ⟨b⟩ := r.unitary
    obtain ⟨⟨_,hc⟩,_⟩ :=
      Chart.controlled u hsetup ht r.genuine (Bar.paired b) Measure.haar ψ hψ hpow hdeck
    refine vector_native u R hpr hc X.strong ?_
    apply InfinitesimalAction.weak
    exact averaged V₁.source _ (fun g y z ↦ by rw [Model.rightF,V₁.right]) hσ

end BMSZ.Theory.WavefrontRow
