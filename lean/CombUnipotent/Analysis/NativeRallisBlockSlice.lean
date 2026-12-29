import CombUnipotent.Analysis.NativeRallisBlockSchwartz

/-! # Local sections for the stabilizer and the reciprocal bundles -/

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

namespace BlockSlice
open Directional.Slice
open Cayley OneParam

abbrev ambient (u : F.Coordinates) :=
  Cayley.lie (u.frame.native.forms.smallForm u.frame.native.space) u.frame.native.forms.b

set_option maxHeartbeats 1000000 in
theorem native (u : F.Coordinates) : Model (NativeCoordinates.action u.second.e) (ambient u) := by
  let p := u.frame.native
  let B := NativeCoordinates.action u.second.e
  let W := p.forms
  let a := p.splitCoordinates
  have hk := u.C₂.finite F.phase.target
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

theorem stabilizer (u : F.Coordinates) :
    Model ((NativeCoordinates.action u.second.e).comp u.frame.native.W.small.subtype)
      (ambient u ⊓ upper u.frame.native.W) :=
  (native u).subgroup (upper_affine u.frame.native.W)

abbrev base (u : F.Coordinates) := pr u.frame.native.W.small

theorem hausdorff (u : F.Coordinates) :
    T2Space (U.G ⧸ u.frame.native.W.small) :=
  Iwasawa.hausdorff u.frame.native.closed

theorem continuous_base (u : F.Coordinates) : Continuous (base u) :=
  pr_continuous

set_option maxHeartbeats 800000 in
theorem bundles (u : F.Coordinates) {v : TargetSchwartz.Tangent u → U.G}
    (hv : Extension.Product {d | Direction d} v)
    (χ : u.frame.native.W.small →* ℂ) (hc : Continuous (targetScalar χ))
    (hc' : Continuous (targetScalar (fun s ↦ (χ s)⁻¹))) :
    ∃ d, ∃ C C' : Bundle (base u) U.G (Slice.Coordinates d),
      Cosets C u.frame.native.W.small.subtype (targetScalar χ) ∧
      Cosets C' u.frame.native.W.small.subtype (targetScalar (fun s ↦ (χ s)⁻¹)) ∧
      SmoothCharts C (NativeCoordinates.action u.second.e) (fun y t ↦ y * v t) ∧
      SmoothCharts C' (NativeCoordinates.action u.second.e) (fun y t ↦ y * v t) := by
  obtain ⟨d,⟨p⟩⟩ := (native u).affine_section (upper_affine u.frame.native.W)
  have h₁ : Continuous (normalizedHom χ) := hc
  have h₂ : Continuous (normalizedHom (dual χ)) := hc'
  have n := stabilizer u
  have hB := u.C₂.cont
  exact ⟨d,p.bundle hB n h₁,p.bundle hB n h₂,
    p.cosets hB n h₁,p.cosets hB n h₂,p.charts hB n h₁ hv,p.charts hB n h₂ hv⟩

end BlockSlice

end Directional.OnBlocks

end BMSZ.Theory.GoodIntegral
