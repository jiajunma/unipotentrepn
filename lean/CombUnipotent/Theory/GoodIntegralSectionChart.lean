import CombUnipotent.Theory.GoodIntegralSectionGeometry

/-! # Deriving all four weak regularity conditions for a row -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

open Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open Analysis.OpenCell Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

variable {Z} {k : Cases s xs} {u : Z.family.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections RG} {Y : Sections UG}

set_option maxHeartbeats 2300000 in
theorem SectionGeometry.chart_of_tests (z : SectionGeometry Z X k u ψ L Y)
    (hψ : u.frame.native.Natural ψ) (h : ScalarTests u ψ) :
    ParabolicChart Z X k u ψ L Y := by
  cases z with
  | chart R R' hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hT₁ hT₂ hσ hπ w =>
    have := Chart.separated u L₂ hr'
    let a := sectionOfValues u ψ L₁ _ hπ₀ hl hc₁' hs₁
    let b := sectionOfValues u (reciprocal ψ) L₂ _ hσ₀ hr' hc₂' hs₂
    obtain ⟨hτ,hτ'⟩ := h.regular hψ a b
    refine .chart R R' hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hT₁ hT₂ ?_ ?_ hτ hτ' w
    · apply InfinitesimalAction.weak
      exact averaged R.source _ (fun g y z ↦ by rw [Model.rightF,R.right]) hσ
    · apply InfinitesimalAction.weak
      exact averaged R'.source _ (fun g y z ↦ by rw [Model.rightF,R'.right]) hπ

end Directional

end BMSZ.Theory.GoodIntegral
