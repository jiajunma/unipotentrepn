import CombUnipotent.Analysis.OpenCellCompactWittGroupPlane

/-! # The flag subgroup and its action on the middle quotient -/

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


def Stable (g : H) : Prop := ∀ z, ∃ w, B g (W.l z) = W.l w

theorem stable_inv {g} (h : W.Stable g) : W.Stable g⁻¹ := by
  let L := (ContinuousLinearMap.adjoint W.l.toContinuousLinearMap).comp
    ((B g).comp W.l.toContinuousLinearMap)
  have he (z) : B g (W.l z) = W.l (L z) := by
    obtain ⟨w,hw⟩ := h z
    change _ = W.l (ContinuousLinearMap.adjoint W.l.toContinuousLinearMap (B g (W.l z)))
    rw [hw,Gram.left_inverse]
  have hi : Function.Injective L.toLinearMap := by
    intro x y e
    have h : B g (W.l x) = B g (W.l y) := (he x).trans ((congrArg W.l e).trans (he y).symm)
    have ht := congrArg (B g⁻¹) h
    apply W.l.injective
    simpa only [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,← map_mul,
      inv_mul_cancel,map_one] using! ht
  intro z
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi z
  refine ⟨w,?_⟩
  change L w = z at hw
  rw [← hw,← he,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,
    ← map_mul,inv_mul_cancel,map_one]
  rfl

def flag : Subgroup H where
  carrier := {g | W.Stable g}
  one_mem' := fun z ↦ ⟨z,by rw [map_one]; rfl⟩
  inv_mem' := W.stable_inv
  mul_mem' := by
    intro x y hx hy z
    obtain ⟨z',hz⟩ := hy z
    obtain ⟨z'',he⟩ := hx z'
    exact ⟨z'',by rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hz,he]⟩

theorem quotient {g} (h : g ∈ W.flag) (x : U) : ∃ u z, B g (W.j x) = W.j u + W.l z := by
  apply W.perp
  intro z
  obtain ⟨w,hw⟩ := W.stable_inv h z
  have e : W.l z = B g (W.l w) := by
    rw [← hw,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,
      ← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [e,W.preserve,W.null_left]

def small : Subgroup H where
  carrier := {g | g ∈ W.flag ∧ ∀ x, ∃ z, B g (W.j x) = W.j x + W.l z}
  one_mem' := ⟨W.flag.one_mem,fun x ↦ ⟨0,by simp⟩⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    refine ⟨W.flag.mul_mem hg hh,fun x ↦ ?_⟩
    obtain ⟨z,hz⟩ := hh' x
    obtain ⟨w,hw⟩ := hg' x
    obtain ⟨u,hu⟩ := (show W.Stable g from hg) z
    exact ⟨w+u,by rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,
      hz,map_add,hw,hu,map_add,add_assoc]⟩
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    refine ⟨W.flag.inv_mem hg,fun x ↦ ?_⟩
    obtain ⟨z,hz⟩ := hg' x
    obtain ⟨w,hw⟩ := W.stable_inv hg z
    have he := congrArg (B g⁻¹) hz
    rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,← map_mul,
      inv_mul_cancel,map_one,map_add,hw] at he
    change W.j x = B g⁻¹ (W.j x) + W.l w at he
    exact ⟨-w,by rw [map_neg,← sub_eq_add_neg]; exact (eq_sub_iff_add_eq).mpr he.symm⟩

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
