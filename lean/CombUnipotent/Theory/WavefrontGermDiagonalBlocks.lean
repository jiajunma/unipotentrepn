import CombUnipotent.Theory.WavefrontGermTraceTables

/-! # The embedded Levi preserves all three real summands -/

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

def InBlocks (g : U.G) : Prop :=
  let W := u.frame.native.W
  let B := NativeCoordinates.action u.second.e
  g ∈ W.flag ∧
    (∀ x, ∃ y, B g (W.j x) = W.j y) ∧
    ∀ z, ∃ w, B g (W.dual z) = W.dual w

theorem inBlocks_mul {g h : U.G} (hg : InBlocks u g) (hh : InBlocks u h) :
    InBlocks u (g*h) := by
  refine ⟨u.frame.native.W.flag.mul_mem hg.1 hh.1,fun x ↦ ?_,fun z ↦ ?_⟩
  · obtain ⟨y,hy⟩ := hh.2.1 x
    obtain ⟨w,hw⟩ := hg.2.1 y
    exact ⟨w,by rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hy,hw]⟩
  obtain ⟨y,hy⟩ := hh.2.2 z
  obtain ⟨w,hw⟩ := hg.2.2 y
  exact ⟨w,by rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hy,hw]⟩

theorem levi_blocks {g : U.G} (hg : g ∈ Levi u) : InBlocks u g := by
  obtain ⟨l,rfl⟩ := hg
  let W := u.frame.native.W
  have h : l.2.val ∈ W.levi := l.2.prop
  have hz : InBlocks u l.2.val := ⟨h.1,fun x ↦ ⟨x,h.2.1 x⟩,h.2.2⟩
  apply inBlocks_mul u _ hz
  refine ⟨?_,fun x ↦ ⟨_,u.frame.native.Y.middle l.1 x⟩,fun z ↦
    ⟨z,u.frame.native.Y.split l.1 _ (W.dual_orth z)⟩⟩
  exact (show W.Stable (u.frame.embedding l.1) from
    fun z ↦ ⟨z,u.frame.native.Y.split l.1 _ (W.orth z)⟩)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
