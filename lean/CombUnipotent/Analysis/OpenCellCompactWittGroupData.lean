import CombUnipotent.Analysis.OpenCellCompactRadicalCoverPolynomial

/-! # Real form data before choosing the target parabolic or its radical -/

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


/-- The form, the given middle and flag summands and the full target matrix group.
There are no subgroups or group decompositions in these data. -/
structure Coordinates (B : H →* (D →L[ℝ] D)) (U Z I : Type*)
    [FiniteDimensional ℝ D]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] where
  j : U →ₗᵢ[ℝ] D
  l : Z →ₗᵢ[ℝ] D
  a : I → U →ₗ[ℝ] U
  b : I → D →ₗ[ℝ] D
  c : I → Z →ₗ[ℝ] Z
  M : Hyperbolic.Space b
  size : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z
  isometry : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ
  middle : ∀ x, ∃ y, M.R (j x) = j y
  orth : ∀ z u, ⟪l z,j u⟫_ℝ = 0
  null : ∀ z w, M.form (l z) (l w) = 0
  middle_op : ∀ i x, b i (j x) = j (a i x)
  flag_op : ∀ i z, b i (l z) = l (c i z)
  preserve : ∀ h x y, M.form (B h x) (B h y) = M.form x y
  commute : ∀ i h x, B h (b i x) = b i (B h x)
  full : ∀ L : D ≃ₗ[ℝ] D, (∀ i x, L (b i x) = b i (L x)) →
    (∀ x y, M.form (L x) (L y) = M.form x y) → ∃ h, ∀ x, B h x = L x
  cover : ∃ z, ∀ x, B x = 1 → x = 1 ∨ x = z

namespace Coordinates
variable (W : Coordinates B U Z I)

def plane : U × Z →ₗ[ℝ] D := W.j.toLinearMap.coprod W.l.toLinearMap

theorem plane_apply (x) : W.plane x = W.j x.1 + W.l x.2 := rfl

theorem injective : Function.Injective W.plane := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [W.plane_apply] at hx
  have he := congrArg (ContinuousLinearMap.adjoint W.j.toContinuousLinearMap) hx
  rw [map_add,Gram.left_inverse,Gram.adjoint_zero W.j (W.orth x.2),add_zero,map_zero] at he
  rw [he,map_zero,zero_add] at hx
  exact Prod.ext he (W.l.injective (hx.trans (map_zero _).symm))

theorem null_left (z x) : W.M.form (W.l z) (W.j x) = 0 := by
  obtain ⟨u,hu⟩ := W.middle x
  rw [Hyperbolic.Space.form,hu,real_inner_comm,W.orth]

theorem null_right (x z) : W.M.form (W.j x) (W.l z) = 0 := by
  rw [W.M.swap,W.null_left,mul_zero]

theorem radical (z x) : W.M.form (W.plane (0,z)) (W.plane x) = 0 := by
  rw [W.plane_apply,W.plane_apply,map_zero,zero_add,W.M.add_right,W.null_left,W.null,zero_add]

theorem ops (i x) : W.plane (W.a i x.1,W.c i x.2) = W.b i (W.plane x) := by
  rw [W.plane_apply,W.plane_apply,map_add,W.middle_op,W.flag_op]

end Coordinates

end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
