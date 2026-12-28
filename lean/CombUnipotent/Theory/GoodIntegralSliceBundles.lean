import CombUnipotent.Theory.GoodIntegralSliceNormalized

/-! # Common quotient charts for the two normalized line bundles -/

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

abbrev base (u : F.Coordinates k) := pr u.frame.native.W.small

theorem hausdorff (u : F.Coordinates k) :
    T2Space (U.G ⧸ u.frame.native.W.small) :=
  Iwasawa.hausdorff u.frame.native.closed

theorem continuous_base (u : F.Coordinates k) : Continuous (base u) :=
  pr_continuous

set_option maxHeartbeats 800000 in
theorem bundles (u : F.Coordinates k) {v : Schwartz.Tangent u → U.G}
    (hv : Extension.Product {d | Direction d} v)
    (χ : u.frame.native.W.small →* ℂ) (hc : Continuous (targetScalar χ))
    (hc' : Continuous (targetScalar (fun s ↦ (χ s)⁻¹))) :
    ∃ d, ∃ C C' : Bundle (base u) U.G (Coordinates d),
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

end Slice

end Directional

end BMSZ.Theory.GoodIntegral
