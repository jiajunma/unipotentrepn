import CombUnipotent.Analysis.OpenCellCompactWittGroupClassTwo

/-! # Canonical unipotent radical in the finite covering group -/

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


open ContinuousLinearMap RadicalCover

theorem root (g) (hg : g ∈ W.upper) : ∃ h ∈ W.upper, B (h*h) = B g := by
  have hz (x) : x + delta B g x = B g x := by rw [delta_apply,add_sub_cancel]
  have he (i x) : delta B g (W.b i x) = W.b i (delta B g x) := by
    rw [delta_apply,delta_apply,W.commute,map_sub]
  obtain ⟨h,hh⟩ := W.lift (RadicalCover.root (delta B g)) (fun i x ↦ by
    rw [root_apply,root_apply,he,he,map_sub,map_add,map_smul,map_smul])
    (root_preserves W.M (W.cube hg) (fun x y ↦ by rw [hz,hz,W.preserve]))
  have hf (z) : B h (W.l z) = W.l z := by
    have h0 : delta B g (W.l z) = 0 := by rw [delta_apply,W.fixed hg,sub_self]
    rw [hh,root_apply,h0,map_zero,smul_zero,smul_zero,add_zero,sub_zero]
  refine ⟨h,⟨⟨(show W.Stable h from fun z ↦ ⟨z,hf z⟩),fun x ↦ ?_⟩,hf⟩,?_⟩
  · obtain ⟨z,hz⟩ := W.shift hg x
    have hx : delta B g (W.j x) = W.l z := by rw [delta_apply,hz,add_sub_cancel_left]
    exact ⟨(1/2:ℝ) • z,by rw [hh,root_apply,hx,delta_apply,W.fixed hg,sub_self,smul_zero,
      sub_zero,map_smul]⟩
  · apply ContinuousLinearMap.ext
    intro x
    rw [map_mul,mul_def,comp_apply,hh,hh,square (W.cube hg),hz]

theorem data : RadicalCover.Data B W.upper where
  small := W.cover
  root := W.root
  unipotent := W.unipotent
  two _ hx _ hy _ hw :=
    W.shear_commute
      (W.upper.mul_mem (W.upper.mul_mem (W.upper.mul_mem hx hy) (W.upper.inv_mem hx))
        (W.upper.inv_mem hy))
      hw (W.commutator _ hx _ hy)

def radicalGroup := RadicalCover.lift W.data

theorem radical_faithful : Set.InjOn B W.radicalGroup := RadicalCover.faithful W.data

theorem radical_image {x} (hx : x ∈ W.upper) :
    ∃ z y, B z = 1 ∧ y ∈ W.radicalGroup ∧ x = z*y := RadicalCover.image W.data x hx

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
