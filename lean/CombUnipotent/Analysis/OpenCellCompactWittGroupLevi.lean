import CombUnipotent.Analysis.OpenCellCompactWittGroupRadical

/-! # A block diagonal Levi subgroup in the full cover -/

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

def opp : D →ₗ[ℝ] Z := (LinearMap.snd _ _ _).comp W.frame.symm.toLinearMap

theorem opp_apply (x) : W.opp (W.frame x) = x.2 := by
  simp [opp]

theorem dual_apply (z) : W.frame ((0,0),z) = W.dual z := by simp [frame_apply]

theorem opp_dual (z) : W.opp (W.dual z) = z := by rw [← W.dual_apply,W.opp_apply]

theorem dual_injective : Function.Injective W.dual :=
  Function.LeftInverse.injective W.opp_dual

theorem opp_op (i x) : W.opp (W.b i x) = W.M.opposite W.c i (W.opp x) := by
  obtain ⟨x,rfl⟩ := W.frame.surjective x
  rw [← W.frame_ops,W.opp_apply,W.opp_apply]

theorem dual_op (i z) : W.b i (W.dual z) = W.dual (W.M.opposite W.c i z) := by
  rw [← W.dual_apply,← W.frame_ops]
  simp only [map_zero,W.dual_apply]

theorem dual_inv (g) (h : ∀ z, ∃ w, B g (W.dual z) = W.dual w) :
    ∀ z, ∃ w, B g⁻¹ (W.dual z) = W.dual w := by
  let L := W.opp.comp ((B g).toLinearMap.comp W.dual)
  have he (z) : B g (W.dual z) = W.dual (L z) := by
    obtain ⟨w,hw⟩ := h z
    change _ = W.dual (W.opp (B g (W.dual z)))
    rw [hw,W.opp_dual]
  have hi : Function.Injective L := by
    intro x y e
    have ht := congrArg (B g⁻¹) ((he x).trans ((congrArg W.dual e).trans (he y).symm))
    apply W.dual_injective
    simpa only [← comp_apply,← mul_def,← map_mul,inv_mul_cancel,map_one] using! ht
  intro z
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi z
  refine ⟨w,?_⟩
  rw [← hw,← he,← comp_apply,← mul_def,← map_mul,inv_mul_cancel,map_one]
  rfl

def levi : Subgroup H where
  carrier := {g | g ∈ W.flag ∧ (∀ x, B g (W.j x) = W.j x) ∧
    ∀ z, ∃ w, B g (W.dual z) = W.dual w}
  one_mem' := ⟨W.flag.one_mem,by simp,fun z ↦ ⟨z,by simp⟩⟩
  mul_mem' := by
    rintro g h ⟨hg,hg',hg''⟩ ⟨hh,hh',hh''⟩
    refine ⟨W.flag.mul_mem hg hh,fun x ↦ ?_,fun z ↦ ?_⟩
    · rw [map_mul,mul_def,comp_apply,hh',hg']
    · obtain ⟨v,hv⟩ := hh'' z
      obtain ⟨u,hu⟩ := hg'' v
      exact ⟨u,by rw [map_mul,mul_def,comp_apply,hv,hu]⟩
  inv_mem' := by
    rintro g ⟨hg,hg',hg''⟩
    refine ⟨W.flag.inv_mem hg,fun x ↦ ?_,W.dual_inv _ hg''⟩
    have h := congrArg (B g⁻¹) (hg' x).symm
    rw [← comp_apply,← mul_def,← map_mul,inv_mul_cancel,map_one] at h
    exact h

theorem kernel_levi (g : H) (h : B g = 1) : g ∈ W.levi :=
  ⟨(show W.Stable g from fun z ↦ ⟨z,by rw [h];rfl⟩),fun _ ↦ by rw [h];rfl,
    fun z ↦ ⟨z,by rw [h];rfl⟩⟩

theorem levi_small : W.levi ≤ W.small := by
  rintro g ⟨hg,hg',-⟩
  exact ⟨hg,fun x ↦ ⟨0,by rw [hg',map_zero,add_zero]⟩⟩

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
