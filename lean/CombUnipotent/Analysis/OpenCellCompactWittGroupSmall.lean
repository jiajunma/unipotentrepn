import CombUnipotent.Analysis.OpenCellCompactWittGroupDiagonal

/-! # The flag kernel is the product of the small Levi and the lifted radical -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Induction
namespace WittParabolic
variable {H U D Z I : Type*} [Group H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {B : H →* (D →L[ℝ] D)}
namespace Coordinates
variable (W : Coordinates B U Z I)


open ContinuousLinearMap

theorem levis {g} (hg : g ∈ W.flag) : ∃ r ∈ W.levi, ∀ z, B r (W.l z) = B g (W.l z) := by
  obtain ⟨r,h⟩ := W.lift (W.diagonal g) (W.diagonal_op hg) (W.diagonal_preserve hg)
  have h₁ (z) : B r (W.l z) = W.l (W.planeEnd g z) := by
    have he := W.diagonal_apply g ((0,z),0)
    simpa only [W.frame_apply,map_zero,zero_add,add_zero,h] using he
  refine ⟨r,⟨(show W.Stable r from fun z ↦ ⟨_,h₁ z⟩),fun x ↦ ?_,fun z ↦ ?_⟩,
    fun z ↦ (h₁ z).trans (W.planeEnd_apply hg z)⟩
  · have he := W.diagonal_apply g ((x,0),0)
    simpa only [W.frame_apply,map_zero,zero_add,add_zero,h] using he
  · exact ⟨W.oppositeEnd g z,by rw [h,← W.dual_apply,W.diagonal_apply,map_zero,W.dual_apply]⟩

theorem upper_le : W.upper ≤ W.small := fun _ h ↦ h.1

theorem radical_le : W.radicalGroup ≤ W.upper := RadicalCover.lower W.data

theorem small_factor (g) :
    g ∈ W.small ↔ ∃ r ∈ W.levi, ∃ n ∈ W.radicalGroup, g = r*n := by
  constructor
  · intro hg
    obtain ⟨r,hr,he⟩ := W.levis hg.1
    have hu : r⁻¹*g ∈ W.upper := by
      refine ⟨W.small.mul_mem (W.small.inv_mem (W.levi_small hr)) hg,fun z ↦ ?_⟩
      rw [map_mul,mul_def,comp_apply,← he,← comp_apply,← mul_def,← map_mul,inv_mul_cancel,map_one]
      rfl
    obtain ⟨z,n,hz,hn,h⟩ := W.radical_image hu
    exact ⟨_,W.levi.mul_mem hr (W.kernel_levi _ hz),n,hn,
      by rw [mul_assoc,← h,mul_inv_cancel_left]⟩
  · rintro ⟨r,hr,n,hn,rfl⟩
    exact W.small.mul_mem (W.levi_small hr) (W.upper_le (W.radical_le hn))

theorem upper_normal {g} (hg : g ∈ W.flag) {n} (hn : n ∈ W.upper) :
    g*n*g⁻¹ ∈ W.upper := by
  have hi : g⁻¹ ∈ W.flag := W.flag.inv_mem hg
  have hf (z) : B (g*n*g⁻¹) (W.l z) = W.l z := by
    obtain ⟨w,hw⟩ := W.stable_inv hg z
    rw [map_mul,map_mul,mul_def,mul_def,comp_apply,comp_apply,hw,W.fixed hn,← hw,
      ← comp_apply,← mul_def,← map_mul,mul_inv_cancel,map_one]
    rfl
  refine ⟨⟨(show W.Stable (g*n*g⁻¹) from fun z ↦ ⟨z,hf z⟩),fun x ↦ ?_⟩,hf⟩
  obtain ⟨u,z,he⟩ := W.quotient hi x
  obtain ⟨w,hw⟩ := W.shift hn u
  obtain ⟨y,hy⟩ := (show W.Stable g from hg) w
  have hm : B n (B g⁻¹ (W.j x)) = B g⁻¹ (W.j x) + W.l w := by
    rw [he,map_add,hw,W.fixed hn]; abel
  refine ⟨y,?_⟩
  rw [map_mul,map_mul,mul_def,mul_def,comp_apply,comp_apply,hm,map_add,hy,
    ← comp_apply,← mul_def,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem radical_normal {g} (hg : g ∈ W.flag) {n} (hn : n ∈ W.radicalGroup) :
    g*n*g⁻¹ ∈ W.radicalGroup :=
  RadicalCover.normalize W.data (fun _ he ↦ W.upper_normal hg he) _ hn

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
