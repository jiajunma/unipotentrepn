import CombUnipotent.Theory.GoodIntegralInducedGlobal
import CombUnipotent.Theory.GoodIntegralInducedFixed
import CombUnipotent.Theory.GoodIntegralSmallSections
import CombUnipotent.Theory.GoodIntegralSchwartzNative

/-! # Strong continuity and infinitesimal action on the actual small sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional
open GoodOscillator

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

attribute [local instance] conjugateGroup
variable {Z} {k : Cases s xs} {u : Z.family.Coordinates k}
  {ψ : u.frame.native.large →* ℂ} {Y : Sections UG}

set_option maxHeartbeats 1200000 in
theorem SmallSections.weak_action (v : SmallSections Z X u ψ Y) :
    WeakAction (S := UG) Y.τ := by
  obtain ⟨p,hp,⟨c⟩⟩ := Schwartz.small_chart u
  cases v with
  | charts R R' hpr hσ hπ =>
    have h := R.profiles.orbit R.probes R.right R.topology hp c u.C₂.cont
    exact VectorDerivatives.target (S := UG) _ R.jet.derivative h

end Directional
end BMSZ.Theory.GoodIntegral
