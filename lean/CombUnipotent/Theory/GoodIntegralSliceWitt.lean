import CombUnipotent.Theory.GoodIntegralSliceAffine

/-! # The actual small subgroup as an affine condition -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

open WittParabolic
variable {H U D Z I : Type} [Group H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {B : H →* (D →L[ℝ] D)} (W : WittParabolic.Coordinates B U Z I)

/-- Send the flag and the middle summand into the flag. -/
def upper : Submodule ℝ (D →L[ℝ] D) where
  carrier := {X |
    (∀ z, X (W.l z) ∈ W.l.toLinearMap.range) ∧
    (∀ x, X (W.j x) ∈ W.l.toLinearMap.range)}
  zero_mem' := ⟨fun _ ↦ Submodule.zero_mem _,fun _ ↦ Submodule.zero_mem _⟩
  add_mem' := fun hx hy ↦
    ⟨fun z ↦ Submodule.add_mem _ (hx.1 z) (hy.1 z),fun x ↦ Submodule.add_mem _ (hx.2 x) (hy.2 x)⟩
  smul_mem' := fun a _ hx ↦
    ⟨fun z ↦ Submodule.smul_mem _ a (hx.1 z),fun x ↦ Submodule.smul_mem _ a (hx.2 x)⟩

theorem upper_affine : Affine B W.small (upper W) where
  member g := by
    constructor
    · rintro ⟨hf,hj⟩
      refine ⟨fun z ↦ ?_,fun x ↦ ?_⟩
      · obtain ⟨w,hw⟩ := (show W.Stable g from hf) z
        exact ⟨w-z,by change W.l (w-z) = B g (W.l z) - W.l z; rw [hw,map_sub]⟩
      · obtain ⟨w,hw⟩ := hj x
        exact ⟨w,by change W.l w = B g (W.j x) - W.j x; rw [hw,add_sub_cancel_left]⟩
    · rintro ⟨hf,hj⟩
      refine ⟨show W.Stable g from fun z ↦ ?_,fun x ↦ ?_⟩
      · obtain ⟨w,hw⟩ := hf z
        change W.l w = B g (W.l z) - W.l z at hw
        exact ⟨w+z,by rw [map_add,hw,sub_add_cancel]⟩
      · obtain ⟨w,hw⟩ := hj x
        change W.l w = B g (W.j x) - W.j x at hw
        exact ⟨w,by rw [hw,add_sub_cancel]⟩
  mul X hx Y hy := by
    have hm (y) (h : Y y ∈ W.l.toLinearMap.range) : (X*Y) y ∈ W.l.toLinearMap.range := by
      obtain ⟨z,hz⟩ := h
      change X (Y y) ∈ _
      rw [← hz]
      exact hx.1 z
    exact ⟨fun z ↦ hm _ (hy.1 z),fun x ↦ hm _ (hy.2 x)⟩

end Slice

end BMSZ.Theory.GoodIntegral.Directional
