import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzInduction

/-! # A smooth orthogonal residual for injective families -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel Packing MeasureTheory Filter Topology ContDiff
open scoped Classical InnerProductSpace

namespace Gram
variable {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]

open ContinuousLinearMap

def matrix (T : Z →L[ℝ] D) := (adjoint T).comp T

theorem invertible {T : Z →L[ℝ] D} (h : Function.Injective T) : (matrix T).IsInvertible := by
  have hi : Function.Injective (matrix T).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    change adjoint T (T z) = 0 at hz
    apply h
    rw [map_zero,← inner_self_eq_zero (𝕜 := ℝ),← adjoint_inner_left T,hz,inner_zero_left]
  have hb := And.intro hi (LinearMap.injective_iff_surjective.mp hi)
  exact ⟨(LinearEquiv.ofBijective (matrix T).toLinearMap hb).toContinuousLinearEquiv,rfl⟩

def residual (T : Z →L[ℝ] D) (x : D) :=
  x - T ((matrix T).inverse (adjoint T x))

theorem residual_eq {T : Z →L[ℝ] D} (h : Function.Injective T)
    {x v : D} (hv : ∀ z, ⟪T z,v⟫_ℝ = 0)
    (hx : ∃ z, x = v + T z) : residual T x = v := by
  obtain ⟨z,rfl⟩ := hx
  have e : adjoint T v = 0 :=
    ext_inner_left ℝ (fun u ↦ by rw [adjoint_inner_right,hv,inner_zero_right])
  rw [residual,map_add,e,zero_add,(invertible h).inverse_apply_eq.mpr
    (show adjoint T (T z) = matrix T z from rfl),add_sub_cancel_right]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem smooth {T : V → Z →L[ℝ] D} {f : V → D} (h : ∀ x, Function.Injective (T x))
    (ht : ContDiff ℝ ∞ T) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ residual (T x) (f x)) := by
  let L : (Z →L[ℝ] D) ≃ₗᵢ[ℝ] (D →L[ℝ] Z) := adjoint
  have ha : ContDiff ℝ ∞ (fun x ↦ adjoint (T x)) := L.contDiff.comp ht
  have hm : ContDiff ℝ ∞ (fun x ↦ matrix (T x)) := ha.clm_comp ht
  have hi : ContDiff ℝ ∞ (fun x ↦ (matrix (T x)).inverse) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ ContDiffAt.comp x (g := ContinuousLinearMap.inverse)
      (invertible (h x)).contDiffAt_map_inverse hm.contDiffAt
  exact hf.sub (ht.clm_apply (hi.clm_apply (ha.clm_apply hf)))

end Gram
end BMSZ.Analysis.OpenCell.Induction
