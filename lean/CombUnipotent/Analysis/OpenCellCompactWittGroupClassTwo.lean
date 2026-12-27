import CombUnipotent.Analysis.OpenCellCompactWittGroupPreimage

/-! # The radical matrix group has nilpotency class at most two -/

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

theorem shear {g} (h : g ∈ W.upper) (h' : ∀ x, B g (W.j x) = W.j x) (x) :
    ∃ z, B g x = x + W.l z := by
  obtain ⟨u,z,he⟩ := W.triangular h x
  have ht (y) : W.M.form (W.j y) (B g x - x) = 0 := by
    have hh := W.preserve g (W.j y) x
    rw [h'] at hh
    unfold Hyperbolic.Space.form at *
    rw [map_sub,inner_sub_left,hh,sub_self]
  obtain ⟨v,hv⟩ := W.middle u
  have hm := ht v
  rw [he,W.M.add_right,W.null_right,add_zero,Hyperbolic.Space.form,hv,inner_self_eq_zero] at hm
  have hu := (W.M.R.injective ((hv.trans hm).trans (map_zero _).symm))
  rw [hu,zero_add] at he
  exact ⟨z,by rw [← he]; abel⟩

theorem shear_commute {g w} (h : g ∈ W.upper) (hw : w ∈ W.upper)
    (h' : ∀ x, B g (W.j x) = W.j x) : Commute (B g) (B w) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z,hz⟩ := W.shear h h' x
  obtain ⟨u,t,he⟩ := W.triangular hw x
  have hv := (sub_eq_iff_eq_add.mp he)
  rw [mul_def,mul_def,comp_apply,comp_apply,hz,map_add,W.fixed hw,hv,
    map_add,map_add,h',W.fixed h,hz]
  abel

theorem commutator (g) (hg : g ∈ W.upper) (h) (hh : h ∈ W.upper) (u) :
    B (g*h*g⁻¹*h⁻¹) (W.j u) = W.j u := by
  have he (x) (hx : x ∈ W.upper) (y) (hy : y ∈ W.upper) (v) :
      B (x*y) (W.j v) = B (y*x) (W.j v) := by
    obtain ⟨z,hz⟩ := W.shift hx v
    obtain ⟨t,ht⟩ := W.shift hy v
    rw [map_mul,map_mul,mul_def,mul_def,comp_apply,comp_apply,hz,ht,
      map_add,map_add,W.fixed hx,W.fixed hy,hz,ht]
    abel
  rw [mul_assoc (g*h),map_mul,mul_def,comp_apply,he _ (W.upper.inv_mem hg) _ (W.upper.inv_mem hh),
    ← comp_apply,← mul_def,← map_mul]
  simp [mul_assoc]

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
