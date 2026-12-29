import CombUnipotent.Analysis.NativeRallisBlockModular

/-! # Schwartz space and the target product chart -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional.OnBlocks

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind}
  {F : BlockRow A U R s}
  {u : F.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

open Analysis.OpenCell.Kernel Analysis.Positive
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite ClassicalGroup.inv BlockPlane.locally_small BlockPlane.locally_large

namespace TargetSchwartz
open Directional.Schwartz

abbrev Tangent (u : F.Coordinates) :=
  ↥(Cayley.lie (u.frame.native.forms.smallForm u.frame.native.space) u.frame.native.forms.b)

set_option maxHeartbeats 900000 in
theorem small_chart (u : F.Coordinates) :
    ∃ v : Tangent u → U.G, Extension.Product {d | Direction d} v ∧
      Nonempty (Extension.MatrixFrame (NativeCoordinates.action u.second.e) v) := by
  let p := u.frame.native
  have hj := p.splitCoordinates.middle p.space p.form
  exact p.forms.target_chart p.space hj p.form p.diagonal
    p.splitCoordinates.image u.C₃.cont F.cont (u.C₂.finite F.phase.target)

/-- The matrix chart, the weight and the group in this construction
are exactly those of the smaller side of the given doubled row. -/
theorem small_space (u : F.Coordinates) :
    Nonempty (Space (size (NativeCoordinates.action u.second.e))) := by
  obtain ⟨v,hv,⟨hc⟩⟩ := small_chart u
  have := FiniteDimensional.completeSpace ℝ (Tangent u)
  exact exists_space u.C₂.cont hv hc

end TargetSchwartz

end Directional.OnBlocks

end BMSZ.Theory.GoodIntegral
