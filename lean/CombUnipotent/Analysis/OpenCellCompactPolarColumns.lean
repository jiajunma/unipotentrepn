import CombUnipotent.Analysis.OpenCellCompactPolarIsometry

/-! # Orthogonal columns from a maximal isotropic plane -/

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
variable {l : E →ₗᵢ[ℝ] D} {a : I → E →ₗ[ℝ] E} {b : I → D →ₗ[ℝ] D}
  {u : E →ₗ[ℝ] D}
variable (M : Hyperbolic.Space b)
    (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
    (hd : Module.finrank ℝ D = 2 * Module.finrank ℝ E)
    (hl : ∀ x y, M.form (l x) (l y) = 0)

include hR in
omit [FiniteDimensional ℝ D] in
theorem square (x : D) : M.R (M.R x) = M.sign • x := by
  apply ext_inner_right ℝ
  intro y
  rw [M.flip,hR,real_inner_smul_left,real_inner_comm]

omit [FiniteDimensional ℝ D] in
theorem rotate (i : I) : ∃ j, ∀ x, b i (M.R x) = M.R (b j x) := by
  obtain ⟨t,ht⟩ := M.transpose i
  refine ⟨M.adj t,fun x ↦ ?_⟩
  apply ext_inner_right ℝ
  intro y
  rw [M.compatible,M.involution,real_inner_comm y,ht,real_inner_comm]

def columns (l : E →ₗᵢ[ℝ] D) : E × E →ₗ[ℝ] D :=
  l.toLinearMap.coprod (M.R.toLinearMap.comp l.toLinearMap)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem columns_apply (x : E × E) : columns M l x = l x.1 + M.R (l x.2) := rfl

include hR hl in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem columns_inner (x y : E × E) :
    ⟪columns M l x,columns M l y⟫_ℝ = ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ := by
  have hz (u v) : ⟪M.R (l u),l v⟫_ℝ = 0 := hl v u
  rw [columns_apply,columns_apply,inner_add_left,inner_add_right,inner_add_right,
    hR,l.inner_map_map,l.inner_map_map,hz,real_inner_comm (M.R (l y.2)),hz,zero_add,add_zero]

include hR hl hd in
theorem columns_bijective : Function.Bijective (columns M l) := by
  have hi : Function.Injective (columns M l) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he := columns_inner M hR hl x x
    rw [hx,inner_zero_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
    exact Prod.ext (norm_eq_zero.mp (by nlinarith : ‖x.1‖ = 0))
      (norm_eq_zero.mp (by nlinarith : ‖x.2‖ = 0))
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod,hd,two_mul])).mp hi⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem columns_rotate (x : E × E) (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ) :
    M.R (columns M l x) = columns M l (M.sign • x.2,x.1) := by
  rw [columns_apply,columns_apply,map_add,square M hR,map_smul,add_comm]

end CompactFlags
end Compact
end BMSZ.Analysis.OpenCell
