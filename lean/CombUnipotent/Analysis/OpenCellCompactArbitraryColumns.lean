import CombUnipotent.Analysis.OpenCellCompactArbitraryPolar

/-! # Partial isometries between doubled isotropic planes -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace CompactFlags
variable {E D I : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
variable {a : I → E →ₗ[ℝ] E} {b : I → D →ₗ[ℝ] D}
  (M : Hyperbolic.Space b) (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (l w : E →ₗᵢ[ℝ] D) (hl : ∀ x y, M.form (l x) (l y) = 0)
  (hw : ∀ x y, M.form (w x) (w y) = 0)


def coords : D →ₗ[ℝ] E × E :=
  (LinearMap.adjoint l.toLinearMap).prod
    (LinearMap.adjoint (M.R.toLinearMap.comp l.toLinearMap))

theorem coords_inner (x : D) (z : E × E) :
    ⟪x,columns M l z⟫_ℝ =
      ⟪(coords M l x).1,z.1⟫_ℝ + ⟪(coords M l x).2,z.2⟫_ℝ := by
  rw [columns_apply,inner_add_right,coords,LinearMap.prod_apply]
  exact congrArg₂ (· + ·) (LinearMap.adjoint_inner_left l.toLinearMap _ _).symm
    (LinearMap.adjoint_inner_left (M.R.toLinearMap.comp l.toLinearMap) _ _).symm

theorem coords_ext {x y : D}
    (h : ∀ z, ⟪x,columns M l z⟫_ℝ = ⟪y,columns M l z⟫_ℝ) :
    coords M l x = coords M l y := by
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro z
    simpa only [coords_inner,inner_zero_right,add_zero] using h (z,0)
  · apply ext_inner_right ℝ
    intro z
    simpa only [coords_inner,inner_zero_right,zero_add] using h (0,z)

include hR hl in
theorem coords_columns (z : E × E) :
    coords M l (columns M l z) = z := by
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro y
    have h := columns_inner M hR hl z (y,0)
    simpa only [coords_inner,inner_zero_right,add_zero] using h
  · apply ext_inner_right ℝ
    intro y
    have h := columns_inner M hR hl z (0,y)
    simpa only [coords_inner,inner_zero_right,zero_add] using h

def transportPartial : D →ₗ[ℝ] D := (columns M w).comp (coords M l)

theorem transportPartial_apply (x : D) :
    transportPartial M l w x = columns M w (coords M l x) := rfl

theorem transportPartial_inner (x y : D) :
    ⟪transportPartial M l w x,y⟫_ℝ = ⟪x,transportPartial M w l y⟫_ℝ := by
  rw [transportPartial_apply,transportPartial_apply,real_inner_comm y,
    coords_inner,coords_inner,real_inner_comm (coords M l x).1,
    real_inner_comm (coords M l x).2]

include hR hl hw in
theorem transportPartial_inverse (x : D) :
    transportPartial M l w (transportPartial M w l (transportPartial M l w x)) =
      transportPartial M l w x := by
  simp only [transportPartial_apply,coords_columns M hR l hl,coords_columns M hR w hw]

include hR hl in
theorem transportPartial_left (x : E →ₗᵢ[ℝ] D) (z : E) :
    transportPartial M l x (l z) = x z := by
  have he : transportPartial M l x (columns M l (z,0)) = columns M x (z,0) := by
    rw [transportPartial_apply,coords_columns M hR l hl]
  simpa [columns_apply] using he

end CompactFlags

end Compact
end BMSZ.Analysis.OpenCell
