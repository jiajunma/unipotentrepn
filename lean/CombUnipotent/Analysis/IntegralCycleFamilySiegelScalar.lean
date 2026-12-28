import CombUnipotent.Analysis.IntegralCycleFamilyChartSeries
import CombUnipotent.Analysis.OpenCellRallisResidual

/-! # Recover the normalized smooth scalar realization from a parabolic chart -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

open Moment.Cycle.Stabilizer.FamilyBounds

variable {A₀ : Stage} {i : Cases s xs}
  {Z : Weak.Diagrams A₀.toClassicalGroup U R s xs q i} {X : Smooth A₀}
  {u : Z.family.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} {Y : Sections U}

set_option maxHeartbeats 1700000 in
theorem ParabolicChart.scalar (h : ParabolicChart Z X k u ψ L Y) :
    Nonempty (ScalarSection u ψ L) := by
  cases h with
  | chart V₁ V₂ hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂
      hT₁ hT₂ hσ hπ hτ hτ' w =>
    refine ⟨⟨_,?_,hs₁,?_⟩⟩
    · intro x y hxy
      apply hl
      funext g
      obtain ⟨p,b,hg⟩ := u.frame.native.decompose g
      rw [hg,L₁.left _ p.prop,L₁.left _ p.prop,L₁.compact,L₁.compact,hxy]
    · intro x t b
      rw [← L₁.compact,hπ₀,map_one,one_mul,L₁.left _ t.prop,hc₁',L₁.compact]

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
