import CombUnipotent.Theory.WavefrontVector
import CombUnipotent.Theory.DistributionCharacter

/-! # The Levi product action and the normalized section action -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]

def action {G : Type} [Group G] (π : G →* (E →L[ℂ] E)) : Action G where
  V := E
  act := {
    toFun := fun g ↦ (π g).toLinearMap
    map_one' := LinearMap.ext fun x ↦ by rw [map_one]; rfl
    map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by rw [map_mul]; rfl }
  cont g := (π g).continuous

def twist {G L : Type} [Group G] [Group L] (π : G →* (E →L[ℂ] E))
    (χ : L →* ℂ) : Action (G × L) where
  V := E
  act := {
    toFun := fun g ↦ χ g.2 • (π g.1).toLinearMap
    map_one' := LinearMap.ext fun x ↦ by simp
    map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by
      change χ (g.2*h.2) • π (g.1*h.1) x = χ g.2 • π g.1 (χ h.2 • π h.1 x)
      rw [map_mul,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,map_smul,mul_smul] }
  cont g := continuous_const.smul (π g.1).continuous

def sectionAction (Y : Sections U) : Action U.G := action Y.τ

end BMSZ.Theory.WavefrontRow.Incidence.Germs
