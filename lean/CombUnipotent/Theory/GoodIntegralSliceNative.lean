import CombUnipotent.Theory.GoodIntegralSliceWitt

/-! # Matrix models for the target and the actual Witt subgroup -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

open Analysis.OpenCell.Kernel Analysis.Positive
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite ClassicalGroup.inv NativePlane.locally_small NativePlane.locally_large

namespace Slice
open Cayley OneParam

abbrev ambient (u : F.Coordinates k) :=
  Cayley.lie (u.frame.native.forms.smallForm u.frame.native.space) u.frame.native.forms.b

set_option maxHeartbeats 1000000 in
theorem native (u : F.Coordinates k) : Model (NativeCoordinates.action u.second.e) (ambient u) := by
  let p := u.frame.native
  let B := NativeCoordinates.action u.second.e
  let W := p.forms
  let a := p.splitCoordinates
  have hk := u.C₂.finite (F.phase k).target
  have hj := a.middle p.space p.form
  have hb := proper_matrix B u.C₂.cont
    (W.closed_right p.space hj p.form p.diagonal a.image) hk.isCompact
  refine ⟨hb,hk,?_,?_⟩
  · have ht : Tendsto B (𝓝 1) (𝓝 1) := by simpa using hb.continuous.tendsto 1
    filter_upwards [ht.eventually near_read] with g hg
    exact group_back _ _ _ (W.small_preserves p.space p.form p.diagonal g) hg.1
  · intro X hX t
    have he := exp_preserves _ _ X hX t
    let L := NormedSpace.exp (t • X)
    let e := LinearEquiv.ofBijective L.toLinearMap (exp_bijective (t • X))
    obtain ⟨g,hg⟩ := u.C₂.full a.right e he.2 (fun x y ↦ by
      rw [← W.small_apply p.space p.form,← W.small_apply p.space p.form]
      exact he.1 x y)
    exact ⟨g,ContinuousLinearMap.ext hg⟩

theorem stabilizer (u : F.Coordinates k) :
    Model ((NativeCoordinates.action u.second.e).comp u.frame.native.W.small.subtype)
      (ambient u ⊓ upper u.frame.native.W) :=
  (native u).subgroup (upper_affine u.frame.native.W)

end Slice

end Directional

end BMSZ.Theory.GoodIntegral
