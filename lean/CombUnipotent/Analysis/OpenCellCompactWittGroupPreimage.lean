import CombUnipotent.Analysis.OpenCellCompactWittGroupFlag

/-! # The full preimage of the unipotent radical -/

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

def upper : Subgroup H where
  carrier := {g | g ∈ W.small ∧ ∀ z, B g (W.l z) = W.l z}
  one_mem' := ⟨W.small.one_mem,fun _ ↦ by simp⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    exact ⟨W.small.mul_mem hg hh,fun z ↦ by rw [map_mul,mul_def,comp_apply,hh',hg']⟩
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    refine ⟨W.small.inv_mem hg,fun z ↦ ?_⟩
    have h := congrArg (B g⁻¹) (hg' z).symm
    rw [← comp_apply,← mul_def,← map_mul,inv_mul_cancel,map_one] at h
    exact h

theorem fixed {g} (h : g ∈ W.upper) (z) : B g (W.l z) = W.l z := h.2 z

theorem shift {g} (h : g ∈ W.upper) (u) : ∃ z, B g (W.j u) = W.j u + W.l z := h.1.2 u

theorem triangular {g} (h : g ∈ W.upper) (x) : ∃ u z, B g x - x = W.j u + W.l z := by
  apply W.perp
  intro z
  have he := W.preserve g (W.l z) x
  rw [W.fixed h] at he
  unfold Hyperbolic.Space.form at *
  rw [map_sub,inner_sub_left,he,sub_self]

def delta (B : H →* (D →L[ℝ] D)) (g) := (B g).toLinearMap - LinearMap.id

omit [FiniteDimensional ℝ D] in
theorem delta_apply (g) (x) : delta B g x = B g x - x := rfl

theorem second {g} (h : g ∈ W.upper) (x) : ∃ z, delta B g (delta B g x) = W.l z := by
  obtain ⟨u,z,hx⟩ := W.triangular h x
  obtain ⟨w,hw⟩ := W.shift h u
  refine ⟨w,?_⟩
  rw [delta_apply,delta_apply,hx,map_add,hw,W.fixed h]
  abel

theorem cube {g} (h : g ∈ W.upper) (x) : delta B g (delta B g (delta B g x)) = 0 := by
  obtain ⟨z,hz⟩ := W.second h x
  rw [hz,delta_apply,W.fixed h,sub_self]

theorem unipotent (g) (h : g ∈ W.upper) (he : B (g*g) = 1) : B g = 1 := by
  have hz (x) : x + delta B g x = B g x := by rw [delta_apply,add_sub_cancel]
  have ht (x) : x + delta B g x + delta B g (x + delta B g x) = x := by
    rw [hz,hz,← comp_apply,← mul_def,← map_mul,he]
    rfl
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mp (RadicalCover.no_torsion (W.cube h) ht x)

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
